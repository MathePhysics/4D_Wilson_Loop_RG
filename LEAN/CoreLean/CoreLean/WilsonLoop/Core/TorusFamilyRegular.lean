module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.SmallLiftOfFits
public import CoreLean.WilsonLoop.Core.StepFamilies
public import CoreLean.WilsonLoop.Core.TermsOnLink

@[expose] public section

/-!
# The families of terms on the torus as families of a density

Core, `thm:step-density`(ii): the step forms its new regular terms on the torus (`thm:small-field-step`, `thm:collected-step`). Here the clauses of `def:regular-terms` and
`def:derived-terms` for a family on the torus give those of the family of the density (`regularFamilyOf`). It is the converse of `exists_regularTerms` and `termsOnOfRegularAlong`.

* `torusOver`: a class of pairs with gauge fields on the sets of the torus, read on the lattice of the density.
* `regularFamilyOf_isRegular`, `regularFamilyOf_isRegularAlong`: the clauses one domain at a time.
* `regularFamilyOf_sumCovariant`: the covariance of the sums.
-/

open Finset
open scoped Matrix.Norms.L2Operator Pointwise Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField SupportCont RetainedVariational CubeGrid

variable {N : ℕ}

/-! ### One set of the torus -/

section OneSet

variable {n : ℕ} [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)} {X' : Set (Tor (ellT S'.L S'.mT))} {G : GaugeGroup N}
  (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

/-- The gauge transform of a pair on the torus. -/
theorem pairOnEquiv_gauge (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (q : PairOn N X) :
    pairOnEquiv hX (q.gauge u) = gaugePair S' (fun x => u (x.cast h.symm)) (pairOnEquiv hX q) := by
  refine ((pairOnEquiv hX).symm_apply_eq.1 ((pairOnEquiv_symm_gaugePair hX _ _).trans ?_)).symm
  rw [Equiv.symm_apply_apply]
  exact congrArg q.gauge (funext fun x => congrArg u (Site.cast_symm_cast h x))

/-- The coordinates on the torus as a function of those on the lattice. -/
def torusCoords (y : PairOn.Ambient N X) : PairCoords (N := N) S' X' := (fun b => y.1 ((bondsInEquivOfEq hX).symm b), fun b => y.2 ((bondsInEquivOfEq hX).symm b))

theorem differentiable_torusCoords : Differentiable ℂ (torusCoords (N := N) hX) :=
  (differentiable_pi.2 fun b => differentiable_pi.1 differentiable_fst ((bondsInEquivOfEq hX).symm b)).prodMk
    (differentiable_pi.2 fun b => differentiable_pi.1 differentiable_snd ((bondsInEquivOfEq hX).symm b))

/-- **Holomorphy on the pairs of the torus is holomorphy near the set of our pairs.** -/
theorem PairOn.holomorphicNear_of_holomorphicOnPairs {f : RetainedSmallField.PairOn (N := N) S' X' → ℂ} {𝔇 : Set (RetainedSmallField.PairOn (N := N) S' X')}
    (hf : HolomorphicOnPairs S' G f 𝔇) {𝔘 : Set (PairOn N X)} (h𝔘 : ∀ q ∈ 𝔘, pairOnEquiv hX q ∈ 𝔇) : PairOn.HolomorphicNear G 𝔘 fun q => f (pairOnEquiv hX q) := by
  obtain ⟨O, hO, hD, hloc⟩ := hf
  refine ⟨torusCoords hX ⁻¹' O, hO.preimage (differentiable_torusCoords hX).continuous, ?_, fun q hq hqO => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hD _ (h𝔘 q hq)
  · obtain ⟨F, hF, he⟩ := hloc (pairOnEquiv hX q) (fun b => hq _) hqO
    obtain ⟨V, hV, hFV⟩ := hF.eventually_analyticAt.exists_mem
    refine ⟨torusCoords hX ⁻¹' (V ∩ {y | ∀ q' ∈ PairManifold S' G X', pairCoords S' q' = y → f q' = F y}),
      (differentiable_torusCoords hX).continuous.continuousAt.preimage_mem_nhds (Filter.inter_mem hV he), F ∘ torusCoords hX, fun y hy => ?_, fun p hp hpV _ => ?_⟩
    · exact ((hFV _ hy.1).differentiableAt.comp y (differentiable_torusCoords hX y)).differentiableWithinAt
    · exact hpV.2 (pairOnEquiv hX p) (fun b => hp _) rfl

/-- **Holomorphy along the families of the torus is holomorphy along our families.** -/
theorem PairOn.holomorphicAlong_of_families {f : RetainedSmallField.PairOn (N := N) S' X' → ℂ} {𝔇 : Set (RetainedSmallField.PairOn (N := N) S' X')}
    (hf : HolomorphicAlongFamilies (pairCoords S') Set.univ (𝔇 ∩ PairManifold S' G X') f) {𝔓 : Set (PairOn N X)} (h𝔓 : ∀ q ∈ 𝔓, pairOnEquiv hX q ∈ 𝔇) :
    PairOn.HolomorphicAlong G Set.univ 𝔓 fun q => f (pairOnEquiv hX q) := fun φ _ hφ hm =>
  hf (φ.map (pairOnEquiv hX)) (Set.mem_univ _) ((differentiable_torusCoords hX).comp_differentiableOn hφ) fun w hw => ⟨h𝔓 _ (hm hw).1, fun b => (hm hw).2 _⟩

/-- Two pairs which agree up to the bonds which are not interior do so on the torus. -/
theorem pairOnEquiv_eqInner {q q' : PairOn N X} (he : q.EqInner q') : (pairOnEquiv hX q).1 = (pairOnEquiv hX q').1 ∧
    ∀ b : XBonds S' X', IsInteriorBond S' (fineSet S' X') b.val.1 b.val.2 → (pairOnEquiv hX q).2 b = (pairOnEquiv hX q').2 b := by
  refine ⟨funext fun b => congrFun he.1 _, fun b hb => he.2 _ ?_⟩
  obtain ⟨b, rfl⟩ := (bondsInEquivOfEq hX).surjective b
  rw [Equiv.symm_apply_apply]
  exact (isInteriorBond_fineSet_cast_iff hX).1 hb

end OneSet

/-! ### The families -/

section Families

variable {C : CubeSystem} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {n : ℕ} (hk : n + 1 ≤ C.k)

/-- The restriction of a configuration on the lattice of the density to a set of the torus. -/
def torusConfig {j : ℕ} (hj : j ≤ C.k) (F : Finset (C.pi j hj).Idx) (V : Config N C.size) : SupportedConfig D.toSeqDom (fineSet D.toSeqDom (C.toTorus ((C.pi j hj).unionSites F))) N :=
  fun b => V ((bondsInEquivOfEq (D.ef_preimage_toTorus ((C.pi j hj).unionSites F))).symm b).1.1 ((bondsInEquivOfEq (D.ef_preimage_toTorus ((C.pi j hj).unionSites F))).symm b).1.2

theorem torusConfig_apply {j : ℕ} (hj : j ≤ C.k) (F : Finset (C.pi j hj).Idx) (V : Config N C.size) (b : bondsIn ((C.pi j hj).unionSites F)) :
    torusConfig D hj F V (bondsInEquivOfEq (D.ef_preimage_toTorus ((C.pi j hj).unionSites F)) b) = V b.1.1 b.1.2 := by
  rw [torusConfig, Equiv.symm_apply_apply]

/-- **A class of pairs with gauge fields on the sets of the torus, read on the lattice of the density.** -/
def torusOver {j : ℕ} (hj : j ≤ C.k) (𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)) :
    PairSetsOver N (C.pi j hj) := fun F =>
  {p | (pairOnEquiv (D.ef_preimage_toTorus ((C.pi j hj).unionSites F)) p.1, torusConfig D hj F p.2) ∈ 𝔒 (C.toTorus ((C.pi j hj).unionSites F))}

variable {D} {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)}

/-- A pair of the class on a set of the torus is a pair of the class on the lattice, with every gauge field on the lattice which restricts to its gauge field. -/
theorem mem_torusOver_iff {j : ℕ} {hj : j ≤ C.k} {F : Finset (C.pi j hj).Idx} {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hX' : X' = C.toTorus ((C.pi j hj).unionSites F))
    (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi j hj).unionSites F : Set (Site C.size))) {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'}
    {U : SupportedConfig D.toSeqDom (fineSet D.toSeqDom X') N} {V : Config N C.size} (hV : ∀ b, U (bondsInEquivOfEq h b) = V b.1.1 b.1.2) :
    ((pairOnEquiv h).symm q, V) ∈ torusOver D hj 𝔒 F ↔ (q, U) ∈ 𝔒 X' := by
  subst hX'
  have e : torusConfig D hj F V = U := funext fun b => by
    rw [torusConfig, ← hV, Equiv.apply_symm_apply]
  show (pairOnEquiv h ((pairOnEquiv h).symm q), _) ∈ 𝔒 _ ↔ _
  rw [Equiv.apply_symm_apply, e]

/-- The pairs of the class on the lattice are the pairs of the class on the torus. -/
theorem mem_overPairs_torusOver {j : ℕ} {hj : j ≤ C.k} {F : Finset (C.pi j hj).Idx} {q : PairOn N ((C.pi j hj).unionSites F)} (hq : q ∈ overPairs (torusOver D hj 𝔒) F) :
    pairOnEquiv (D.ef_preimage_toTorus ((C.pi j hj).unionSites F)) q ∈ pairsOver (S := D.toSeqDom) 𝔒 (C.toTorus ((C.pi j hj).unionSites F)) :=
  hq.elim fun _ hU => ⟨_, hU⟩

variable (D) (E : TermFamily (N := N) D.toSeqDom)

/-- The value of the family of the density at a pair of a set of the torus. -/
theorem regularFamilyOf_symm {F : Finset (C.pi (n + 1) hk).Idx} {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} (hX' : X' = C.toTorus ((C.pi (n + 1) hk).unionSites F))
    (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hk).unionSites F : Set (Site C.size))) (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X')
    (z : (C.cells (n + 1) hk).Idx) : regularFamilyOf D hk E F ((pairOnEquiv h).symm q) z = E X' q (C.emb ((C.cells (n + 1) hk).centre z)) := by
  subst hX'
  exact congrArg (fun q => E _ q (C.emb ((C.cells (n + 1) hk).centre z))) (Equiv.apply_symm_apply _ _)

/-- The domains and the points of the density on the torus. -/
theorem isLocDomain_toTorus {F : Finset (C.pi (n + 1) hk).Idx} (hF : F ∈ Cubes.domains (C.pi (n + 1) hk).num) :
    IsLocDomain D.toSeqDom (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F)) :=
  (D.isLocDomain_iff hk).2 ⟨F, Or.inr (Cubes.mem_domains.1 hF), rfl⟩

theorem emb_mem_TL_inter {F : Finset (C.pi (n + 1) hk).Idx} {z : (C.cells (n + 1) hk).Idx} (hz : z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites F)) :
    C.emb ((C.cells (n + 1) hk).centre z) ∈ D.toSeqDom.TL (n + 1) ∩ C.toTorus ((C.pi (n + 1) hk).unionSites F) :=
  ⟨Scales.emb_mem_T_iff.2 (inLat_centre rfl z), Scales.emb_mem_toTorus.2 (mem_pointsIn.1 hz)⟩

omit [NeZero R] in
/-- A set which fits in half the torus does so on every lattice of the same size. -/
theorem FitsHalfTorus.cast {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') {A : Finset (Site m)} {A' : Finset (Site m')} (hA : ∀ x ∈ A', x.cast e.symm ∈ A) (h : FitsHalfTorus A) :
    FitsHalfTorus A' := by
  subst e
  exact h.mono hA

theorem smallLift_toTorus {F : Finset (C.pi (n + 1) hk).Idx} (hF : FitsHalfTorus ((C.pi (n + 1) hk).unionSites F)) :
    SmallLift D.toSeqDom (C.toTorus ((C.pi (n + 1) hk).unionSites F)) := by
  rw [← gset_eq_toTorus D hk F]
  refine smallLift_of_fitsHalfTorus (S := D.toSeqDom) hk (hF.cast D.size_eq_N0 fun x hx => ?_)
  obtain ⟨y, rfl⟩ : ∃ y : Site C.size, x = y.cast D.size_eq_N0 := ⟨x.cast D.size_eq_N0.symm, (Site.cast_cast_symm _ x).symm⟩
  rw [Site.cast_symm_cast]
  refine mem_unionSites.2 ?_
  exact (iff_of_eq (congrArg (· ∈ F) (cubeOf_stepGrid D hk y))).1 (mem_unionSites.1 hx)

/-- **The covariance of the family of the density under a translation**, at one pair: from that of the family on the torus. -/
theorem regularFamilyOf_translate [NeZero N] {F : Finset (C.pi (n + 1) hk).Idx} {u : (C.pi (n + 1) hk).Idx} {z z' : (C.cells (n + 1) hk).Idx}
    (hz' : (C.cells (n + 1) hk).centre z' = (C.pi (n + 1) hk).centre u + (C.cells (n + 1) hk).centre z) (q : PairOn N ((C.pi (n + 1) hk).unionSites F))
    {x : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hx : x = C.emb ((C.cells (n + 1) hk).centre z))
    (H : Blocks.InLat D.toSeqDom.L (D.toSeqDom.mM + (n + 1)) (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) →
      (fun z ↦ z + D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0)) '' C.toTorus ((C.pi (n + 1) hk).unionSites F) = C.toTorus ((C.pi (n + 1) hk).unionSites (u +ᵥ F)) →
      ∀ h : fineSet D.toSeqDom ((fun z ↦ z + D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0)) '' C.toTorus ((C.pi (n + 1) hk).unionSites F)) =
        Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hk).unionSites (u +ᵥ F) : Set (Site C.size)),
      (∀ p : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (n + 1) hk).unionSites F)),
        (pairOnEquiv h).symm (translatePair D.toSeqDom (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) p) =
          ((pairOnEquiv (D.ef_preimage_toTorus _)).symm p).translate ((C.pi (n + 1) hk).centre u) ((C.pi (n + 1) hk).unionSites_vadd u F)) →
      E _ (translatePair D.toSeqDom (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) (pairOnEquiv (D.ef_preimage_toTorus _) q))
          (x + D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0)) = E _ (pairOnEquiv (D.ef_preimage_toTorus _) q) x) :
    regularFamilyOf D hk E (u +ᵥ F) (q.translate ((C.pi (n + 1) hk).centre u) ((C.pi (n + 1) hk).unionSites_vadd u F)) z' = regularFamilyOf D hk E F q z := by
  have ht' : D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) = C.emb ((C.pi (n + 1) hk).centre u) := by
    rw [D.ef_eq_emb, Site.cast_symm_cast]
  have hset : (fun z ↦ z + D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0)) '' C.toTorus ((C.pi (n + 1) hk).unionSites F) =
      C.toTorus ((C.pi (n + 1) hk).unionSites (u +ᵥ F)) := by
    rw [ht', unionSites_vadd]
    exact D.image_add_toTorus _ _
  have hfs := (congrArg (fineSet D.toSeqDom) hset).trans (D.ef_preimage_toTorus _)
  have e := fun p : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (n + 1) hk).unionSites F)) => pairOnEquiv_symm_translatePair (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) ((C.pi (n + 1) hk).centre u) hfs ((C.pi (n + 1) hk).unionSites_vadd u F) p
  have hlat : Blocks.InLat D.toSeqDom.L (D.toSeqDom.mM + (n + 1)) (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) := by
    have h1 : C.emb ((C.pi (n + 1) hk).centre u) ∈ T C.L C.k C.mT (C.eM + (n + 1)) := Scales.emb_mem_T_iff.2 (inLat_centre rfl u)
    have h2 : D.toSeqDom.ef (((C.pi (n + 1) hk).centre u).cast D.size_eq_N0) ∈ T D.toSeqDom.L D.toSeqDom.k D.toSeqDom.mT (D.toSeqDom.mM + (n + 1)) := Set.mem_of_eq_of_mem ht' h1
    exact (inLat_iff D.toSeqDom.Lpos (SequenceAverages.N0_eq D.toSeqDom) _).2 h2
  have h1 := H hlat hset hfs e
  have h2 := ((e (pairOnEquiv (D.ef_preimage_toTorus _) q)).trans
    (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.translate ((C.pi (n + 1) hk).centre u) ((C.pi (n + 1) hk).unionSites_vadd u F)) ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q))).symm
  have h3 : ∀ w : Tor (ellT C.L C.mT), w = C.emb ((C.pi (n + 1) hk).centre u) → C.emb ((C.cells (n + 1) hk).centre z') = C.emb ((C.cells (n + 1) hk).centre z) + w := by
    rintro _ rfl
    rw [hz', D.emb_add, add_comm]
  subst hx
  exact (congrArg (fun p => (regularFamilyOf D hk E).toFun (u +ᵥ F) p z') h2).trans ((regularFamilyOf_symm D hk E hset hfs _ z').trans
    ((congrArg (E _ _) (h3 _ ht')).trans h1))

/-- **The covariance of the family of the density under a permutation of the coordinates**, at one pair: from that of the family on the torus. -/
theorem regularFamilyOf_permute [NeZero N] {F : Finset (C.pi (n + 1) hk).Idx} (σ : Equiv.Perm (Fin 4)) {z z' : (C.cells (n + 1) hk).Idx}
    (hz' : (C.cells (n + 1) hk).centre z' = (LatticeSymm.coordPerm σ).site ((C.cells (n + 1) hk).centre z)) (q : PairOn N ((C.pi (n + 1) hk).unionSites F))
    (H : ∀ P : SignedPerm, P.σ = σ → (∀ μ, P.neg μ = false) →
      P.applyT '' C.toTorus ((C.pi (n + 1) hk).unionSites F) = C.toTorus ((C.pi (n + 1) hk).unionSites (F.image (LatticeSymm.coordPerm σ).site)) →
      ∀ h : fineSet D.toSeqDom (P.applyT '' C.toTorus ((C.pi (n + 1) hk).unionSites F)) =
        Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hk).unionSites (F.image (LatticeSymm.coordPerm σ).site) : Set (Site C.size)),
      (∀ p : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus ((C.pi (n + 1) hk).unionSites F)), (pairOnEquiv h).symm (permutePair D.toSeqDom P p) =
        ((pairOnEquiv (D.ef_preimage_toTorus _)).symm p).transport ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)) ((C.pi (n + 1) hk).unionSites_image_site _ F)) →
      E _ (permutePair D.toSeqDom P (pairOnEquiv (D.ef_preimage_toTorus _) q)) (P.applyT (C.emb ((C.cells (n + 1) hk).centre z))) =
        E _ (pairOnEquiv (D.ef_preimage_toTorus _) q) (C.emb ((C.cells (n + 1) hk).centre z))) :
    regularFamilyOf D hk E (F.image (LatticeSymm.coordPerm σ).site)
        (q.transport ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)) ((C.pi (n + 1) hk).unionSites_image_site _ F)) z' = regularFamilyOf D hk E F q z := by
  obtain ⟨P, rfl, hP⟩ : ∃ P : SignedPerm, P.σ = σ ∧ ∀ μ, P.neg μ = false := ⟨⟨σ, fun _ => false⟩, rfl, fun _ => rfl⟩
  have hlift : (C.pi (n + 1) hk).liftSymm (.coordPerm P.σ) = .coordPerm P.σ := liftSymm_signedPerm _ _
  have hsites : (C.pi (n + 1) hk).unionSites (F.image (LatticeSymm.coordPerm P.σ).site) = ((C.pi (n + 1) hk).unionSites F).image (LatticeSymm.coordPerm P.σ).site :=
    (unionSites_image_site _ F).trans (by rw [hlift])
  have hset : P.applyT '' C.toTorus ((C.pi (n + 1) hk).unionSites F) = C.toTorus ((C.pi (n + 1) hk).unionSites (F.image (LatticeSymm.coordPerm P.σ).site)) := by
    rw [D.image_applyT_toTorus P hP, hsites]
  have hfs := (congrArg (fineSet D.toSeqDom) hset).trans (D.ef_preimage_toTorus _)
  have htr : ∀ (h' : LatticeSymm C.size) (_ : h' = .coordPerm P.σ)
      (hY : (C.pi (n + 1) hk).unionSites (F.image (LatticeSymm.coordPerm P.σ).site) = ((C.pi (n + 1) hk).unionSites F).image h'.site)
      (p : PairOn N ((C.pi (n + 1) hk).unionSites F)), p.transport (.coordPerm P.σ) hsites = p.transport h' hY := by
    rintro _ rfl _ _
    rfl
  have e := fun p => (pairOnEquiv_symm_permutePair (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) P hP hfs hsites p).trans (htr _ hlift (unionSites_image_site _ F) _)
  have h1 := H P rfl hP hset hfs e
  have h2 := ((e (pairOnEquiv (D.ef_preimage_toTorus _) q)).trans
    (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.transport ((C.pi (n + 1) hk).liftSymm (.coordPerm P.σ)) ((C.pi (n + 1) hk).unionSites_image_site _ F)) ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q))).symm
  have h3 : C.emb ((C.cells (n + 1) hk).centre z') = P.applyT (C.emb ((C.cells (n + 1) hk).centre z)) := by
    rw [hz']
    exact (D.applyT_emb P hP _).symm
  exact (congrArg (fun p => (regularFamilyOf D hk E).toFun (F.image (LatticeSymm.coordPerm P.σ).site) p z') h2).trans ((regularFamilyOf_symm D hk E hset hfs _ z').trans
    ((congrArg (E _ _) h3).trans h1))

/-! ### The clauses -/

variable {D E} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG D.toSeqDom} {E₀ κ : ℝ}

/-- **The regular terms of a step are regular terms of a density** (Core, `def:regular-terms`(i)–(iii), (v), (vi)) on spaces whose pairs are read as pairs of the spaces of the torus. -/
theorem regularFamilyOf_isRegular {α₀ α₁ : ℝ} (h : StepTerms Q (n + 1) α₀ α₁ E₀ κ E) {𝔘 : PairSets N (C.pi (n + 1) hk)}
    (h𝔘 : ∀ F, ∀ q ∈ 𝔘 F, pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) q ∈ pairSpace₂ Q (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F)) α₀ α₁) :
    (regularFamilyOf D hk E).IsRegular G 𝔘 E₀ κ := by
  have hmem : ∀ {X' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {F : Finset (C.pi (n + 1) hk).Idx} (_ : X' = C.toTorus ((C.pi (n + 1) hk).unionSites F))
      (h : fineSet D.toSeqDom X' = Site.cast D.size_eq_N0 '' ((C.pi (n + 1) hk).unionSites F : Set (Site C.size))) (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X'),
      (pairOnEquiv h).symm q ∈ 𝔘 F → q ∈ pairSpace₂ Q (n + 1) X' α₀ α₁ := by
    rintro _ F rfl h q hq
    have h1 := h𝔘 F _ hq
    rwa [Equiv.apply_symm_apply] at h1
  refine ⟨fun F hF z hz => ?_, fun F hF z hz q hq w hw => ?_, fun F hF z hz q hq => ?_, fun F hF hfit u z hz z' hz' q hq hq' => ?_,
    fun σ F hF z hz z' hz' q hq hqr hq' => ?_⟩
  · exact PairOn.holomorphicNear_of_holomorphicOnPairs (D.ef_preimage_toTorus _) (h.holo _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz)) (h𝔘 F)
  · refine (congrArg (fun p => E _ p _) (pairOnEquiv_gauge (D.ef_preimage_toTorus _) w q)).trans ?_
    exact h.gauge_inv _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (h𝔘 F q hq) _ fun x => hw _
  · have h1 : linearSize D.toSeqDom (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F)) = (C.pi (n + 1) hk).linSize F :=
      D.linearSize_toTorus_unionSites hk (Or.inr (Cubes.mem_domains.1 hF))
    rw [← h1]
    exact h.bound _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (h𝔘 F q hq)
  · refine regularFamilyOf_translate D hk E hz' q rfl fun ht hX' hs e => ?_
    refine h.grid_covariant _ ht _ (isLocDomain_toTorus D hk hF) (smallLift_toTorus D hk hfit) _ (emb_mem_TL_inter D hk hz) _ (h𝔘 F q hq) (hmem hX' hs _ ?_)
    exact Set.mem_of_eq_of_mem ((e _).trans (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.translate ((C.pi (n + 1) hk).centre u) ((C.pi (n + 1) hk).unionSites_vadd u F))
      ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q))) hq'
  · refine regularFamilyOf_permute D hk E σ hz' q fun P _ hP hX' hs e => ?_
    refine h.perm_covariant P hP _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (h𝔘 F q hq) (fun b => (hqr _).1) (fun b => (hqr _).2) (hmem hX' hs _ ?_)
    exact Set.mem_of_eq_of_mem ((e _).trans (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.transport ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)) ((C.pi (n + 1) hk).unionSites_image_site _ F))
      ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q))) hq'

/-- **The terms of a step on the pairs of the constructions are such terms of a density** (Core, `def:derived-terms`(i)–(iii), (v), (vi)). -/
theorem regularFamilyOf_isRegularAlong (T : TermsOn Q (n + 1) 𝔒 E₀ κ) : (regularFamilyOf D hk T.E).IsRegularAlong G (torusOver D hk 𝔒) E₀ κ := by
  refine ⟨fun F hF z hz V => ?_, fun F hF z hz q hq q' hq' he => ?_, fun F hF z hz q hq hqr w hw hq' => ?_, fun F hF z hz q hq => ?_,
    fun F hF hfit u z hz z' hz' q V hq hq' => ?_, fun σ F hF z hz z' hz' q V hq hqr hq' => ?_⟩
  · exact PairOn.holomorphicAlong_of_families (D.ef_preimage_toTorus _) (T.holo _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) (torusConfig D hk F V)) fun q hq => hq
  · have h1 := pairOnEquiv_eqInner (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) he
    exact T.interior_local _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (mem_overPairs_torusOver hq) _ (mem_overPairs_torusOver hq') h1.1 h1.2
  · have e := pairOnEquiv_gauge (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) w q
    refine (congrArg (fun p => T.E _ p _) e).trans ?_
    exact T.gauge_inv _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (mem_overPairs_torusOver hq) (fun b => (hqr _).1) (fun b => (hqr _).2) _ (fun x => hw _)
      (e ▸ mem_overPairs_torusOver hq')
  · have h1 : linearSize D.toSeqDom (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F)) = (C.pi (n + 1) hk).linSize F :=
      D.linearSize_toTorus_unionSites hk (Or.inr (Cubes.mem_domains.1 hF))
    rw [← h1]
    exact T.bound _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _ (mem_overPairs_torusOver hq)
  · refine regularFamilyOf_translate D hk T.E hz' q rfl fun ht hX' hs e => ?_
    refine T.grid_covariant _ ht _ (isLocDomain_toTorus D hk hF) (smallLift_toTorus D hk hfit) _ (emb_mem_TL_inter D hk hz) _
      (torusConfig D hk F V) hq
      ((mem_torusOver_iff (hj := hk) hX' hs (V := (LatticeSymm.translation ((C.pi (n + 1) hk).centre u)).moveConfig V) fun b => ?_).1 ?_)
    · exact (congrArg (fun p => PairOn.U p b) (e (torusConfig D hk F V, 0))).trans (PairOn.translate_U_eq _ (torusConfig_apply D hk F V) b)
    · exact Set.mem_of_eq_of_mem (congrArg (·, (LatticeSymm.translation ((C.pi (n + 1) hk).centre u)).moveConfig V) ((e _).trans (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.translate ((C.pi (n + 1) hk).centre u) ((C.pi (n + 1) hk).unionSites_vadd u F))
        ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q)))) hq'
  · refine regularFamilyOf_permute D hk T.E σ hz' q fun P _ hP hX' hs e => ?_
    refine T.perm_covariant P hP _ (isLocDomain_toTorus D hk hF) _ (emb_mem_TL_inter D hk hz) _
      (torusConfig D hk F V) hq
      (fun b => (hqr _).1) (fun b => (hqr _).2)
      ((mem_torusOver_iff (hj := hk) hX' hs (V := ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)).moveConfig V) fun b => ?_).1 ?_)
    · exact (congrArg (fun p => PairOn.U p b) (e (torusConfig D hk F V, 0))).trans (PairOn.transport_U_eq _ (torusConfig_apply D hk F V) b)
    · exact Set.mem_of_eq_of_mem (congrArg (·, ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)).moveConfig V) ((e _).trans (congrArg (fun p : PairOn N ((C.pi (n + 1) hk).unionSites F) => p.transport ((C.pi (n + 1) hk).liftSymm (.coordPerm σ)) ((C.pi (n + 1) hk).unionSites_image_site _ F))
        ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F))).symm_apply_apply q)))) hq'

/-- **The sum of the family of the density over the torus** is that of the family on the torus. -/
theorem finsum_regularSumAt_eq_sumIn (V : Config N C.size) :
    ∑ᶠ (z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (_ : z ∈ D.toSeqDom.TL (n + 1)), regularSumAt (S := D.toSeqDom) hG (n + 1) E (V.cast D.size_eq_N0) z =
      ∑ c, (regularFamilyOf D hk E).sumIn (C.spacing 0) hG univ V c := by
  obtain ⟨E', he⟩ : ∃ E' : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj), E' (n + 1) hk = regularFamilyOf D hk E :=
    ⟨fun j hj => if h : j = n + 1 then by subst h; exact regularFamilyOf D hk E else ⟨fun _ _ _ => 0⟩, by simp⟩
  have h1 := finsum_regularSumAt_regularTermFamily D hk E' hG V
  rw [he] at h1
  rw [← h1]
  refine finsum_mem_congr rfl fun z hz => finsum_congr fun X => finsum_congr fun hX => ?_
  obtain ⟨F, hF, rfl, c, -, rfl⟩ := exists_domain_point hk hX.1 ⟨hz, hX.2⟩
  rw [regularTermFamily_apply D hk E' hF rfl (D.ef_preimage_toTorus _) _ c rfl, he]
  exact (regularFamilyOf_symm D hk E rfl (D.ef_preimage_toTorus _) _ c).symm

/-- **The covariance of the sums of a family of the density** (Core, `def:regular-terms`(iv), `def:derived-terms`(iv)) from that of the family on the torus on a class of pairs. -/
theorem regularFamilyOf_sumCovariant {a : ℝ} {𝔇 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X)}
    (h : ∀ hj : n + 1 ≤ D.toSeqDom.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry D.toSeqDom (n + 1)) (B : SequenceIndex.LBond (fullSeq D.toSeqDom (n + 1) hj) → Matrix (Fin N) (Fin N) ℂ),
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) → ∀ U : Config N (SequenceAverages.N0 D.toSeqDom),
        MinimalField (fullSeq D.toSeqDom (n + 1) hj) hG a (fun c ↦ expU (Complex.I • B c)) U →
        (∀ X, IsLocDomain D.toSeqDom (n + 1) X → currentPair D.toSeqDom hG X U ∈ 𝔇 X) →
        (∀ X, IsLocDomain D.toSeqDom (n + 1) X → currentPair D.toSeqDom hG X (isometryConfig D.toSeqDom r U) ∈ 𝔇 X) →
        ∑ᶠ (z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (_ : z ∈ D.toSeqDom.TL (n + 1)), regularSumAt hG (n + 1) E (isometryConfig D.toSeqDom r U) z =
          ∑ᶠ (z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (_ : z ∈ D.toSeqDom.TL (n + 1)), regularSumAt hG (n + 1) E U z)
    {𝔘 : PairSets N (C.pi (n + 1) hk)} (h𝔘 : ∀ F, ∀ q ∈ 𝔘 F, pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) q ∈ 𝔇 (C.toTorus ((C.pi (n + 1) hk).unionSites F)))
    (h0 : ∀ q, q ∈ 𝔇 (C.toTorus ((C.pi (n + 1) hk).unionSites ∅))) : (regularFamilyOf D hk E).SumCovariant hG hk a 𝔘 := by
  obtain ⟨ε, hε, H⟩ := h hk
  refine ⟨ε, hε, fun r U U' hU hU' h1 h2 => ?_⟩
  obtain ⟨B, hB, hBε, hUm⟩ := hU
  have hmem : ∀ V : Config N C.size, (∀ F ∈ Cubes.domains (C.pi (n + 1) hk).num, PairOn.ofCurrent (C.spacing 0) hG ((C.pi (n + 1) hk).unionSites F) V ∈ 𝔘 F) →
      ∀ X, IsLocDomain D.toSeqDom (n + 1) X → currentPair D.toSeqDom hG X (V.cast D.size_eq_N0) ∈ 𝔇 X := by
    intro V hV X hX
    obtain ⟨F, hF, rfl⟩ := (D.isLocDomain_iff hk).1 hX
    rcases hF with rfl | hF
    · exact h0 _
    · have h3 := h𝔘 F _ (hV F (Cubes.mem_domains.2 hF))
      have h4 := pairOnEquiv_symm_currentPair D hG (D.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites F)) V
      rw [show PairConcrete.aC D.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) from congrArg _ D.a0_toSeqDom] at h4
      rw [← h4, Equiv.apply_symm_apply] at h3
      exact h3
  have e : isometryConfig D.toSeqDom ⟨r.P, r.t, r.t_mem⟩ (U.cast D.size_eq_N0) = U'.cast D.size_eq_N0 := hU'.symm
  have h3 := H ⟨r.P, r.t, r.t_mem⟩ B hB hBε (U.cast D.size_eq_N0) hUm (hmem U h1) (by rw [e]; exact hmem U' h2)
  rw [e] at h3
  exact ((finsum_regularSumAt_eq_sumIn hk U').symm.trans h3).trans (finsum_regularSumAt_eq_sumIn hk U)

end Families

end WilsonLoop

end CoreLean

end
