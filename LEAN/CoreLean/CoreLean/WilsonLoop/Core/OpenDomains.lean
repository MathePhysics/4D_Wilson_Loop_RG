module

public import CoreLean.WilsonLoop.Core.InvariantCore
public import CoreLean.WilsonLoop.Core.OpenClasses
public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.TorusIsometryCells

@[expose] public section

/-!
# Open domains of the `𝐑`-terms

The new terms of a step are formed on a neighbourhood of a pair if the domains of the old terms are open in the set of the pairs with values in `G^c` and
`𝔤^c` (`thm:step-density`(iii), Core, `BALABAN_CORE.tex`). This property passes to the domains of the new terms: these are the pairs whose transforms by
the gauge transformations with values in `G`, a compact group, and by finitely many isometries lie in open sets.

* `PairOn.IsRelOpen.forall_gauge`: the pairs whose gauge transforms lie in an open set.
* `RTermFamily.isRelOpen_coreDomain`: the domains of the terms which a construction defines.
* `RTermFamily.IsBounded.isOldTerm`: an `𝐑`-term with an open domain as a function of the pairs on the lattice.
-/

open Set Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

section Pairs

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {X Y : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairOn

/-- The gauge transformation in the ambient space. -/
def gaugeAmbient (u : Site n → GLN) (a : Ambient N X) : Ambient N X :=
  (fun b => (u b.1.2 : Mat) * a.1 b * (((u (b.1.2 + unit n b.1.1))⁻¹ : GLN) : Mat), fun b => (u b.1.2 : Mat) * a.2 b * (((u b.1.2)⁻¹ : GLN) : Mat))

theorem toAmbient_gauge (u : Site n → GLN) (q : PairOn N X) : (q.gauge u).toAmbient = gaugeAmbient u q.toAmbient := rfl

theorem continuous_gaugeAmbient : Continuous fun p : Ambient N X × (Site n → GLN) => gaugeAmbient p.2 p.1 := by
  have h1 : ∀ x, Continuous fun p : Ambient N X × (Site n → GLN) => (p.2 x : Mat) := fun x =>
    Units.continuous_val.comp ((continuous_apply x).comp continuous_snd)
  have h2 : ∀ x, Continuous fun p : Ambient N X × (Site n → GLN) => (((p.2 x)⁻¹ : GLN) : Mat) := fun x =>
    Units.continuous_coe_inv.comp ((continuous_apply x).comp continuous_snd)
  refine (continuous_pi fun b => ?_).prodMk (continuous_pi fun b => ?_)
  · exact ((h1 _).mul ((continuous_apply b).comp (continuous_fst.comp continuous_fst))).mul (h2 _)
  · exact ((h1 _).mul ((continuous_apply b).comp (continuous_snd.comp continuous_fst))).mul (h2 _)

/-- **The pairs all of whose gauge transforms have their image in an open set** form an open set, since the group is compact. -/
theorem IsRelOpen.forall_gauge (hG : G.LieInput) (hGc : IsClosed G.mats) (hc : G.carrier ≤ G.complexified) {D : Set (PairOn N Y)} (hD : IsRelOpen G D)
    {T : PairOn N X → PairOn N Y} {t : Ambient N X → Ambient N Y} (ht : Continuous t) (hT : ∀ q, (T q).toAmbient = t q.toAmbient)
    (hTc : ∀ q : PairOn N X, q.MemComplexified G → (T q).MemComplexified G) :
    IsRelOpen G {q : PairOn N X | ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → T (q.gauge u) ∈ D} := by
  intro q hq hqc
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have hK : IsCompact (Set.pi Set.univ fun _ : Site n => (G.carrier : Set GLN)) := isCompact_univ_pi fun _ => isCompact_iff_compactSpace.2 inferInstance
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := q.toAmbient)
    (P := fun a u => ∀ q' : PairOn N Y, q'.toAmbient = t (gaugeAmbient u a) → q'.MemComplexified G → q' ∈ D) fun u hu => by
      have hu' : ∀ x, u x ∈ G.carrier := fun x => hu x (Set.mem_univ x)
      have h2 := hD _ (hq u hu') (hTc _ (hqc.gauge hG fun x => hc (hu' x)))
      rw [hT, toAmbient_gauge] at h2
      exact ((ht.comp continuous_gaugeAmbient).tendsto (q.toAmbient, u)).eventually h2
  refine h1.mono fun a ha q' hq' hqc' u hu => ha u (fun x _ => hu x) _ ?_ (hTc _ (hqc'.gauge hG fun x => hc (hu x)))
  rw [hT, toAmbient_gauge, hq']

/-- The transport along an isometry which does not reverse directions, in the ambient space. -/
def transportAmbient (h : LatticeSymm n) (hY : Y = X.image h.site) (a : Ambient N X) : Ambient N Y :=
  (fun b => a.1 (preBondIn h hY b), fun b => a.2 (preBondIn h hY b))

theorem toAmbient_transport {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true) (hY : Y = X.image h.site) (q : PairOn N X) :
    (q.transport h hY).toAmbient = transportAmbient h hY q.toAmbient := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show ((q.transport h hY).U b : Mat) = _
    rw [transport_U, ite_eq_left (hs _)]; rfl
  · show (q.transport h hY).J b = _
    rw [transport_J, ite_eq_left (hs _)]; rfl

theorem continuous_transportAmbient (h : LatticeSymm n) (hY : Y = X.image h.site) : Continuous (transportAmbient (N := N) h hY) :=
  (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

theorem isRealInner_iff {q : PairOn N X} : q.IsRealInner G ↔ (∀ b, q.U b ∈ G.carrier) ∧ ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → q.J b ∈ G.lie := by
  classical
  constructor
  · rintro ⟨q₀, h0, h1, h2⟩
    exact ⟨fun b => by rw [h1]; exact (h0 b).1, fun b hb => by rw [h2 b hb]; exact (h0 b).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.U, fun b => if b.1 ∈ innerBondsIn X then q.J b else 0⟩, fun b => ⟨h1 b, ?_⟩, rfl, fun b hb => (ite_eq_left hb).symm⟩
    show (if b.1 ∈ innerBondsIn X then q.J b else 0) ∈ G.lie
    split_ifs with hb
    · exact h2 b hb
    · exact G.zero_mem_lie

/-- The pairs near a pair which is not real are not real. -/
theorem eventually_not_isRealInner (hGc : IsClosed G.mats) {q : PairOn N X} (hq : ¬ q.IsRealInner G) :
    ∀ᶠ a in 𝓝 q.toAmbient, ∀ q' : PairOn N X, q'.toAmbient = a → ¬ q'.IsRealInner G := by
  have hv : ∀ u : GLN, (u : Mat) ∈ G.mats ↔ u ∈ G.carrier := fun u => ⟨fun ⟨w, hw, e⟩ => by rwa [← Units.ext e], fun h => ⟨u, h, rfl⟩⟩
  have hC : IsClosed {a : Ambient N X | (∀ b, a.1 b ∈ G.mats) ∧ ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → a.2 b ∈ G.lie} := by
    refine IsClosed.and ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => hGc.preimage ((continuous_apply b).comp continuous_fst)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ => (GaugeGroup.isClosed_lie hGc).preimage ((continuous_apply b).comp continuous_snd)
  have key : ∀ q' : PairOn N X, q'.toAmbient ∈ {a : Ambient N X | (∀ b, a.1 b ∈ G.mats) ∧ ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → a.2 b ∈ G.lie} ↔
      q'.IsRealInner G := fun q' => (and_congr_left' (forall_congr' fun b => hv _)).trans isRealInner_iff.symm
  refine (hC.isOpen_compl.eventually_mem fun h => hq ((key q).1 h)).mono ?_
  rintro _ ha q' rfl hq'
  exact ha ((key q').2 hq')

end PairOn

namespace RTermFamily

variable {π ρ : CubeGrid n} {w : ℕ} {Dat : (X : Finset π.Idx) → Set (PairOn N (termSites π w X))}

/-- **The domains of the terms of a construction are open** if the sets are at which it is possible. -/
theorem isRelOpen_coreDomain (hG : G.LieInput) (hGc : IsClosed G.mats) (hc : G.carrier ≤ G.complexified) (hDat : ∀ X, PairOn.IsRelOpen G (Dat X))
    (X : Finset π.Idx) : PairOn.IsRelOpen G (coreDomain ρ G w Dat X) := by
  intro q hq hqc
  have h1 := ((hDat X).forall_gauge hG hGc hc (T := id) (t := id) continuous_id (fun _ => rfl) fun _ h => h) q hq.1 hqc
  have h2 : ∀ᶠ a in 𝓝 q.toAmbient, ∀ h : LatticeSymm π.num, ∀ q' : PairOn N (termSites π w X), q'.toAmbient = a → q'.MemComplexified G →
      h ∈ π.gridSymms ρ → IsCarried G h q' → ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site) (e : termSites π w Y = (termSites π w X).image (π.liftSymm h).site)
        (u : Site n → GLN), (∀ x, u x ∈ G.carrier) → (q'.gauge u).transport (π.liftSymm h) e ∈ Dat Y := by
    refine Filter.eventually_all.2 fun h => ?_
    by_cases hh : h ∈ π.gridSymms ρ
    swap
    · exact Eventually.of_forall fun _ _ _ _ hh' => absurd hh' hh
    by_cases hC : IsCarried G h q
    · have hs : ∀ μ, (π.liftSymm h).sign μ = true := (CubeGrid.mem_gridSymms.1 hh).1
      have h3 := ((hDat (X.image h.site)).forall_gauge hG hGc hc (T := fun q' : PairOn N (termSites π w X) =>
        q'.transport (π.liftSymm h) (termSites_image w h X)) (PairOn.continuous_transportAmbient (N := N) _ _) (PairOn.toAmbient_transport hs _)
        fun q' hq' => hq'.transport hG) q (fun u hu => hq.2 h hh hC _ rfl _ u hu) hqc
      refine h3.mono ?_
      rintro a ha q' hq' hqc' - - _ rfl e u hu
      exact ha q' hq' hqc' u hu
    · by_cases hf : FitsHalfTorus (termSites π w X) ∨ h.shift = 0
      · have hr : ¬ q.IsRealInner G := fun hr => hC (Or.inr ⟨hr, hf⟩)
        refine (PairOn.eventually_not_isRealInner hGc hr).mono fun a ha q' hq' _ _ hC' => ?_
        exact absurd (hC'.resolve_right fun h4 => ha q' hq' h4.1) fun h4 => hC (Or.inl h4)
      · exact Eventually.of_forall fun _ _ _ _ _ hC' => (hC'.elim (fun h4 => hC (Or.inl h4)) fun h4 => hf h4.2).elim
  exact (h1.and h2).mono fun a ha q' hq' hqc' => ⟨fun u hu => ha.1 q' hq' hqc' u hu, fun h hh hC => ha.2 h q' hq' hqc' hh hC⟩

end RTermFamily

end Pairs

section Link

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {π : CubeGrid (SequenceAverages.N0 S)} {R : RTermFamily N π} {Xc : Finset π.Idx}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **An `𝐑`-term with an open domain is a term on every set which contains its sites** (`prop:r-potentials-pairs`(c)). -/
theorem RTermFamily.IsBounded.isOldTerm (hR : R.IsBounded G 𝔘 r ϱ κ) (ho : R.HasOpenDomains G) (hX : Xc ∈ Cubes.domains π.num)
    {Y : Set (Tor (ellT S.L S.mT))} (hY : (R.sites Xc : Set (Site (SequenceAverages.N0 S))) ⊆ fineSet S Y) :
    IsOldTerm G Y (R.pairSet Xc) (R.onPairs Xc) (ϱ * Real.exp (-κ * π.linSize Xc)) where
  congr _ _ h1 h2 := (hR.onPairs_congr hX hY h1 h2).1
  reads _ _ h1 h2 := (hR.onPairs_congr hX hY h1 h2).2
  bound q hq := hR.norm_le Xc hX _ hq
  nhds {V} _ _ {φ v₀} h1 h2 h0 hc := by
    have ha : ContinuousAt (fun v => (pairRestrict (R.sites Xc) (φ v)).toAmbient) v₀ :=
      (AnalyticAt.prod (AnalyticAt.pi fun b => h1 _ _) (AnalyticAt.pi fun b => h2 _ _)).continuousAt
    have hq0 : (pairRestrict (R.sites Xc) (φ v₀)).MemComplexified G := fun b => hc.self_of_nhds _ _
    exact ((ha.eventually (ho Xc hX _ h0 hq0)).and hc).mono fun v hv => hv.1 _ rfl fun b => hv.2 _ _
  holo {V} _ _ _ {φ v₀} h1 h2 h3 := hR.analyticAt_onPairs hX h1 h2 h3

end Link

end CoreLean.WilsonLoop

end
