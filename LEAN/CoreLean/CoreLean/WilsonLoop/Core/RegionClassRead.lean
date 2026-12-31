module

public import CoreLean.WilsonLoop.Core.DensityClassRead
public import CoreLean.WilsonLoop.Core.JoinedUsers

@[expose] public section

/-!
# The class of the new scale near the joined pairs

Core, the proof of `thm:step-density`: the second family of the scale `n + 1` is defined on an open class of pairs with a gauge field, which contains the deep pairs. A joined pair of the new term lives on
the support of the term; its restriction to a domain `X ⊆ Λ_{n+1}` is a deep pair of the scale `n + 1`, so that the arguments near its representatives have their pairs on `X` in the class.

* `JoinedToReal.isDeepPair_third`: the restriction of a joined pair to an interior domain of its scale is a deep pair.
* `HistoryTests.BoundaryChangeStep.isGoodAt_lastClass`: the arguments near a joined pair of the new term lie in the class.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Deep

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)}

/-- **The restriction of a joined pair to an interior domain of its own scale is a deep pair**, in the third form. -/
theorem JoinedToReal.isDeepPair_third (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {P : PairData S N} {F : BaseForms N S} (h : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hsep : P.IsSeparated)
    {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ P.X) (hint : ∀ x ∈ X, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k P.j) → z ∈ P.Ω P.j) (hr₀ : ∀ i ≤ P.j, ρ.ρ₀ i ≤ r₀) (hr₁ : ∀ i ≤ P.j, ρ.ρ₁ i ≤ r₁) :
    JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ P.j X p} (P.restrict P.j P.Ω X, F) := by
  refine (h.restrict_set hL hρ hsep hX).restrict (j := P.j) (Ω := P.Ω) subset_rfl fun p' hp' e1 e2 e3 e4 => ?_
  obtain ⟨⟨j', Ω', X', Ub', J', U'⟩, F'⟩ := p'
  dsimp only [PairData.restrict] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  obtain ⟨⟨r, tw, R, hin, hBf⟩, hE⟩ := hp'
  have hθ := hρ.one_le_CJ
  have hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i := hsep.anti
  have hb : IsBelow (⟨P.j, P.Ω, X', Ub', J', P.U⟩ : PairData S N) P.j P.Ω X' := ⟨le_rfl, hsep.zero, hanti, fun _ _ => subset_rfl, subset_rfl⟩
  have hBr : ∀ (B : CoverBox) i, 0 ≤ (B.side : ℝ) * a0 S / sp S.L S.k i * Q.Br := fun B i =>
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (a0_pos _).le) (Lattices.sp_pos S.Lpos _).le) (zero_le_one.trans Q.one_le_Br)
  have key : ∀ {t t' : ℕ → ℝ}, (∀ i ≤ P.j, t i ≤ t' i) → LayerLe (S := S) P.Ω P.Ω P.j P.j X' t t' := fun {t t'} ht x _ l m hl hm => by
    obtain rfl := (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun k _ T _ hT => hT.trans (ht l hl.le)⟩
  have hf : ∀ i ≤ P.j, 0 ≤ ρ.factor .large P.j i := fun i hi => by linarith only [(hρ.factor_mem .large hi).1]
  exact
    { formed := ⟨r, tw, _, .third hin hb,
          hBf.form.restrict (by linarith only [Q.βd_pos]) hsep.zero subset_rfl (key fun i hi => mul_le_mul_of_nonneg_left (hr₁ i hi) (hf i hi)), hBf.regular.below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl fun _ _ => le_rfl⟩
      gauges := ⟨fun i hi B hB => (hin.explicit.1.box_class i hi B hB).mono_const (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr₀ i hi.le) zero_le_one) (hBr B i)),
        fun B hB hB' => (hin.explicit.1.box_top B hB hB').mono_const (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr₀ _ le_rfl) zero_le_one) (hBr B _))⟩
      forms := hE.restrict Q.βd_pos.le hsep.zero subset_rfl (key fun i hi => mul_le_mul_of_nonneg_left (hr₀ i hi) (hf i hi)) (key fun i hi => mul_le_mul_of_nonneg_left (hr₁ i hi) (hf i hi))
        (key fun i hi => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hr₀ i hi) (zero_le_one.trans hθ)) (hf i hi))
      interior := hint
      separated := ⟨hsep.zero, hsep.sep⟩
      scale := rfl
      set := rfl }

end Deep

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

variable {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {X : Finset (C.pi (n + 1) hk).Idx}

variable (S X) in
/-- **The arguments of the new term on `X` whose pair on `X` lies in the class of the new scale**, if `X ⊆ Λ_{n+1}`. -/
def lastClassArgs (𝒪 : RealPairSets S.seqDom N) : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  {x | (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).Λ (n + 1) → x ∈ RepArgs.classRead G 𝒪 (C.toScales.toTorus ((C.pi (n + 1) hk).unionSites X))}

/-- **Near the joined pairs of a new boundary term the arguments have their pair on `X` in the class of the new scale**, if the class is open and contains the deep pairs. -/
theorem isGoodAt_lastClass {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} (h28 : 28 ≤ C.L) (hR : ∀ j ≤ n + 1, 24 ≤ C.R j) (hle : G.carrier ≤ G.complexified)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {r₀ r₁ cJ : ℝ} {𝓡 𝓡₀ : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L)
    (hr₀ : ∀ i ≤ n + 1, ρ.ρ₀ i ≤ r₀) (hr₁ : ∀ i ≤ n + 1, ρ.ρ₁ i ≤ r₁) {𝒪 : RealPairSets S.seqDom N} (h𝒪 : IsPairClass G 𝒪)
    (hdeep : ∀ (X' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))) (p : PairData D₀.toSeqDom N × BaseForms N D₀.toSeqDom), JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ cJ 𝓡 𝓡₀ (n + 1) X' p} p →
      ((restrictPair S.seqDom X' p.1.Ub p.1.J, restrictSupport S.seqDom (RetainedSmallField.fineSet S.seqDom X') p.1.U) :
        RetainedSmallField.PairOn (N := N) S.seqDom X' × SupportedConfig S.seqDom (RetainedSmallField.fineSet S.seqDom X') N) ∈ 𝒪 X')
    -- the pair
    {k : ℕ} {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hsep : P.IsSeparated) (hPj : P.j = n + 1)
    (hPΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) (hPX : P.X = C.toScales.toTorus (S.termSet k X))
    {t₀ ν₁ γ₀ : ℝ} {Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} :
    IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.lastClassArgs X 𝒪) (S.termSites k X) S.labelSites Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  by_cases hXΛ : (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).Λ (n + 1)
  swap
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ h => absurd h hXΛ
  have hXW : (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).support := hXΛ.trans (((t.label.step σ S.hLR).Λ_subset_Ω (n + 1)).trans
    (((t.label.step σ S.hLR).toDomainSeq.Ω_anti (Nat.succ_pos n)).trans ((t.label.step σ S.hLR).Ω_one_subset_support (Nat.succ_pos n))))
  have hXt : (C.pi (n + 1) hk).unionSites X ⊆ S.termSet k X := fun x hx => Finset.mem_inter.2 ⟨((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl hx), hXW hx⟩
  have hXP : C.toScales.toTorus ((C.pi (n + 1) hk).unionSites X) ⊆ P.X := by
    rw [hPX]
    exact Scales.toTorus_mono hXt
  have hD := hP.isDeepPair_third (r₀ := r₀) (r₁ := r₁) (c := cJ) (𝓡₀ := 𝓡₀) h28 hρ hsep hXP (fun x hx y hxy => by
      have h1 : y ∈ S.seqDom.Ω (n + 1) := (t.formation.step hk σ S.hLR).mem_Ω_of_dist_le hR le_rfl (t.label.step σ S.hLR).toDomainSeq (Scales.toTorus_mono hXΛ hx)
        (hxy.trans_eq (congrArg (fun j => 20 * ((D₀.toSeqDom.L : ℝ) ^ D₀.toSeqDom.mM * sp D₀.toSeqDom.L D₀.toSeqDom.k j)) hPj))
      rw [hPj]
      exact (hPΩ (n + 1) le_rfl).ge h1) (fun i hi => hr₀ i (hi.trans hPj.le)) fun i hi => hr₁ i (hi.trans hPj.le)
  rw [hPj] at hD
  refine (isGoodAt_classRead (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
    (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hle h𝒪 hXP (fun y hy => ?_) (hdeep _ _ hD)).mono fun _ hx _ => hx
  obtain ⟨y, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
  have hyA : y ∈ (C.pi (n + 1) hk).unionSites X :=
    Scales.emb_mem_toTorus.1 ((DomainSeq.ef_cast_eq_emb (t.label.step σ S.hLR).toDomainSeq y).subst
        (motive := fun p => p ∈ C.toScales.toTorus ((C.pi (n + 1) hk).unionSites X)) hy)
  obtain ⟨k1, k2⟩ := Finset.mem_inter.1 (hXt hyA)
  exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ k1, Finset.mem_image_of_mem _ k2⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
