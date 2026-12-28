module

public import CoreLean.GridBondSets
public import CoreLean.LAStepGridRep
public import CoreLean.LAStepGridTerms
public import CoreLean.StepActSpaceLog
public import CoreLean.StepActGridAct

@[expose] public section

/-! # `prop:activity-locality`: the activities are determined by the polymer

BALABAN_CORE.tex, `prop:activity-locality`(i), for two steps with the same numbers and a grid map `τ` of a union `W ⊆ Λ` of cubes
of `π_{n+1}` with `τ(W) ⊆ Λ'`, cut-offs with `χ'_{τ(b)} = χ_b`, and potentials with `eq:potentials-transported`: the transport of
a pair of the space of `W` belongs to the space of `τ(W)`; the activities of the polymers `Z ⊆ W` and `τ(Z)` agree at the
restrictions; and `𝖤'(τ(W); τ_*q) = 𝖤(W; q)`. Part (ii), for data of fluctuation integrals with marked factors, is
`ActGrid.actH_map`.
* `ActGrid.restr`: the restriction to a part of the domain; `ActGrid.sbCorr`: the bonds of `𝖻^*(Λ)` correspond;
* `StepMap`: the hypotheses of the proposition; `PotsCorr`: `eq:potentials-transported`; `potsCorr_of_terms`: it holds if the
  terms of the old action correspond (`prop:localised-action`(ii));
* `StepMap.rep_map`: the transported representative; `StepMap.Hp_push`: the activities; `activity_locality`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

/-! ### The bonds -/

/-- A bond of the layer `n` of the walk sequence is a bond of `T^{(n)}`. -/
lemma exists_key {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    (hn : n ≤ S.k) (c : LBond (TT)) (hs : c.1.1 = n) : ∃ b : Bd S n, key S n b = c.1 := by
  have hy : c.1.2.1 ∈ S.TL n := by
    have h : c.1.2.1 ∈ S.TL c.1.1 := c.property.2.1
    rwa [hs] at h
  exact ⟨(c.1.2.2, crd S n c.1.2.1), Prod.ext hs.symm (Prod.ext (levelPoint_crd S hn hy) rfl)⟩

/-- The position of the fine site of a point of `T^{(n)}`. -/
lemma ef_ups {S : SeqDom} {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) :
    S.ef (SFCov.ups (hS S) S.mT S.k n y) = levelPoint S n y := by
  rw [RetainedUnit.ups_eq_upTo, ← upN_eq_upTo]
  exact (levelPoint_eq_ef S hn y).symm

/-- The fine site of a point of `T^{(n)}`. -/
lemma ups_of_ef {S : SeqDom} {n : ℕ} (hn : n ≤ S.k) {y : Site (nn (hS S) S.mT S.k n)} {x : Site (SequenceAverages.N0 S)}
    (h : levelPoint S n y = S.ef x) : SFCov.ups (hS S) S.mT S.k n y = x :=
  emb_injective S.Lpos (SequenceAverages.N0_eq S) ((ef_ups hn y).trans h)

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-- **The restriction of the grid map to a part `Z` of `P`.** -/
def restr {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : Z ⊆ P) : ActGrid A A' Z where
  hk := D.hk
  hL := D.hL
  hmM := D.hmM
  wide := D.wide
  wide' := D.wide'
  R4 := D.R4
  R4' := D.R4'
  τ := D.τ.restrict (Set.preimage_mono (gset_mono hZ))
  sub := fun x hx => D.sub x (gset_mono hZ hx)
  sub' := fun x hx => D.sub' x (gset_mono hZ hx)
  RW_ge := D.RW_ge
  mw_ge := D.mw_ge
  hΩ := D.hΩ
  hΩ' := D.hΩ'
  RX_ge := D.RX_ge
  RWX := D.RWX
  γ_pos := D.γ_pos
  γr_pos := D.γr_pos

/-- Corresponding bonds have corresponding directions, and the map carries their first ends. -/
lemma brel_ups {b : Bd S n} {b' : Bd S' n} (h : D.BRel b b') : b'.1 = D.τ.σ b.1 ∧
    D.τ.map (SFCov.ups (hS S) S.mT S.k n b.2) = SFCov.ups (hS S') S'.mT S'.k n b'.2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, h1, h2⟩ := h
    exact (congrArg (fun p => p.2.2) h2).trans (congrArg D.τ.σ (congrArg (fun p => p.2.2) h1).symm)
  · obtain ⟨x, hx, h1, h2⟩ := D.brel_end h
    rw [ups_of_ef (Nat.le_of_succ_le hj) h1, ups_of_ef (Nat.le_of_succ_le hj') h2]

/-- **The bonds of `𝖻^*(Λ)` with both ends in `P` correspond to those of `𝖻^*(Λ')` with both ends in the image** ("the sets of
bonds" in the proof of `prop:activity-locality`). -/
theorem sbCorr_ends {Λ : Set (Tor (ellT S.L S.mT))} {Λ' : Set (Tor (ellT S'.L S'.mT))} (hΛ : Λ ⊆ stepO S n)
    (hΛ' : Λ' ⊆ stepO S' n) (hP : gset S (n + 1) P ⊆ Λ) (hP' : gset S' (n + 1) (P.image (D.φ (n + 1))) ⊆ Λ')
    (c : LBond (TT)) (hcX : initialFine (TT) c ∈ gfine S (n + 1) P)
    (hend : GridMaps.WGrid.bondEnd (TT) c ∈ gfine S (n + 1) P) :
    c ∈ sBondSet S n (bStarΛ S n Λ) ↔ D.W.lbMap c hcX ∈ sBondSet S' n (bStarΛ S' n Λ') := by
  have hs : c.1.1 = n := D.W.lbond_scale D.inRegion c hcX
  obtain ⟨b, hb⟩ := exists_key (Nat.le_of_succ_le hj) c hs
  obtain ⟨b', hb'⟩ := exists_key (S := S') (hmw := hmw') (hC := hC') (Nat.le_of_succ_le hj') (D.W.lbMap c hcX) hs
  have him : ∀ x ∈ gfine S (n + 1) P, S'.ef (D.τ.map x) ∈ Λ' := fun x hx => hP' (D.image_gfine.subset ⟨x, hx, rfl⟩)
  obtain ⟨e1, e2⟩ := key_ends (Nat.le_of_succ_le hj) hb
  obtain ⟨e1', e2'⟩ := key_ends (Nat.le_of_succ_le hj') hb'
  have i1 : initialFine (TT') (D.W.lbMap c hcX) = D.τ.map (initialFine (TT) c) := D.W.initialFine_lbMap c hcX
  have i2 : GridMaps.WGrid.bondEnd (TT') (D.W.lbMap c hcX) = D.τ.map (GridMaps.WGrid.bondEnd (TT) c) :=
    D.W.bondEnd_lbMap D.inRegion c hcX hend
  have u1 : upN (hS S) S.mT S.k n b.2 = initialFine (TT) c := emb_injective S.Lpos (SequenceAverages.N0_eq S)
    ((levelPoint_eq_ef S (Nat.le_of_succ_le hj) b.2).symm.trans e1.symm)
  have u1' : upN (hS S') S'.mT S'.k n b'.2 = D.τ.map (initialFine (TT) c) :=
    (emb_injective S'.Lpos (SequenceAverages.N0_eq S')
      ((levelPoint_eq_ef S' (Nat.le_of_succ_le hj') b'.2).symm.trans e1'.symm)).trans i1
  have hν : b.1 = c.1.2.2 := congrArg (fun p => p.2.2) hb
  have hν' : b'.1 = D.τ.σ c.1.2.2 := congrArg (fun p => p.2.2) hb'
  have hh : hS S' = hS S := D.W.hS_eq
  have m1 : c ∈ sBondSet S n (bStarΛ S n Λ) ↔ b ∈ bStarΛ S n Λ := ⟨fun ⟨e, he, h3⟩ => by
    rwa [key_injective (Nat.le_of_succ_le hj) (hb.trans h3.symm)], fun h => ⟨b, h, hb⟩⟩
  have m1' : D.W.lbMap c hcX ∈ sBondSet S' n (bStarΛ S' n Λ') ↔ b' ∈ bStarΛ S' n Λ' := ⟨fun ⟨e, he, h3⟩ => by
    rwa [key_injective (Nat.le_of_succ_le hj') (hb'.trans h3.symm)], fun h => ⟨b', h, hb'⟩⟩
  have k1 := mem_bStarΛ_iff S hj hΛ b (by rw [← e1]; exact hP hcX) (by rw [← e2]; exact hP hend)
  have k1' := mem_bStarΛ_iff S' hj' hΛ' b' (by rw [← e1', i1]; exact him _ hcX) (by rw [← e2', i2]; exact him _ hend)
  rw [u1, hν] at k1
  rw [u1', hν'] at k1'
  refine m1.trans (k1.trans ((not_congr ?_).trans (m1'.trans k1').symm))
  have hw : ∀ h' : ℕ, h' = hS S → ((Blocks.InLat S.L (n + 1) (ofs (initialFine (TT) c)
      (fun σ => ((2 * hS S + 1) ^ n : ℕ) * (-(Pi.single c.1.2.2 ((hS S : ℕ) : ℤ)) : Fin 4 → ℤ) σ)) ↔
        Blocks.InLat S'.L (n + 1) (ofs (D.τ.map (initialFine (TT) c))
          (fun σ => ((2 * h' + 1) ^ n : ℕ) * (-(Pi.single (D.τ.σ c.1.2.2) ((h' : ℕ) : ℤ)) : Fin 4 → ℤ) σ)))) := by
    rintro _ rfl
    refine (D.W.inLat_ofs_iff (Nat.succ_le_succ (Nat.le_add_left _ _)) hj hj' hcX _).trans
      (iff_of_eq (congrArg (fun w => Blocks.InLat S'.L (n + 1) (ofs (D.τ.map (initialFine (TT) c)) w)) (funext fun i => ?_)))
    exact congrArg (fun t : ℤ => (((2 * hS S + 1) ^ n : ℕ) : ℤ) * -t)
      (congrFun (GridMaps.single_comp_symm D.τ.σ c.1.2.2 ((hS S : ℕ) : ℤ)) i)
  exact hw _ hh

/-- The same for the bonds with the first end in the interior of `P`. -/
theorem sbCorr {Λ : Set (Tor (ellT S.L S.mT))} {Λ' : Set (Tor (ellT S'.L S'.mT))} (hΛ : Λ ⊆ stepO S n)
    (hΛ' : Λ' ⊆ stepO S' n) (hP : gset S (n + 1) P ⊆ Λ) (hP' : gset S' (n + 1) (P.image (D.φ (n + 1))) ⊆ Λ') :
    D.W.inn.SbCorr (bStarΛ S n Λ) (bStarΛ S' n Λ') := fun c hc =>
  D.sbCorr_ends hΛ hΛ' hP hP' c (D.W.inner_sub hc) (D.W.end_mem hc)

/-! ### The pairs -/

/-- **The transport `τ_*q` of a pair on `P`.** -/
def push (q : PairOn (N := N) S (gset S (n + 1) P)) : PairOn (N := N) S' (gset S' (n + 1) (P.image (D.φ (n + 1)))) :=
  GridMaps.WGrid.pairPush (G := D.W) (X := gset S (n + 1) P) (X' := gset S' (n + 1) (P.image (D.φ (n + 1))))
    (Set.Subset.refl (gfine S (n + 1) P)) D.image_gfine q

omit [NeZero N] in
/-- The transport of a form or a function vanishes off the image. -/
lemma transport_off {S S' : SeqDom} {n : ℕ} {X Y : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X) {α : Type*}
    (d : α) (f : Site (SequenceAverages.N0 S) → α) {y : Site (SequenceAverages.N0 S')} (hy : ¬∃ x ∈ Y, τ.map x = y) :
    τ.transport Y d f y = d :=
  dite_eq_right fun ⟨x, hx, he⟩ => hy ⟨x, hx.1, he⟩

/-- **The restriction of the transported forms** is the transport of the restricted forms. -/
lemma restr_transport (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) :
    restrK S' (gset S' (n + 1) (P.image (D.φ (n + 1)))) (fun μ ν => D.W.τ.transport (gfine S (n + 1) P) 0 (K (D.W.τ.σ.symm μ) (D.W.τ.σ.symm ν))) =
        (fun μ ν => D.W.τ.transport (gfine S (n + 1) P) 0 (restrK S (gset S (n + 1) P) K (D.W.τ.σ.symm μ) (D.W.τ.σ.symm ν))) ∧
      restrψ S' (gset S' (n + 1) (P.image (D.φ (n + 1)))) (D.W.τ.transport (gfine S (n + 1) P) 0 ψ) =
        D.W.τ.transport (gfine S (n + 1) P) 0 (restrψ S (gset S (n + 1) P) ψ) := by
  have him : D.W.τ.map '' gfine S (n + 1) P = gfine S' (n + 1) (P.image (D.φ (n + 1))) := D.image_gfine
  constructor
  · funext μ' ν' y
    obtain ⟨μ, rfl⟩ := D.W.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := D.W.τ.σ.surjective ν'
    beta_reduce
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases hy : ∃ x ∈ gfine S (n + 1) P, D.W.τ.map x = y
    · obtain ⟨x, hx, rfl⟩ := hy
      have hp := D.W.plaqIn_map (W := gfine S (n + 1) P) Set.Subset.rfl hx μ ν
      rw [him] at hp
      have e1 := D.W.τ.transport_map 0 (K μ ν) hx hx
      refine Eq.trans ?_ (D.W.τ.transport_map 0 (restrK S (gset S (n + 1) P) K μ ν) hx hx).symm
      exact if_congr (and_congr D.W.τ.σ.injective.ne_iff hp.symm)
        (by beta_reduce; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact e1) rfl
    · exact Eq.trans (ite_eq_right fun h => hy (him.ge h.2.1)) (transport_off D.W.τ 0 _ hy).symm
  · funext y
    by_cases hy : ∃ x ∈ gfine S (n + 1) P, D.W.τ.map x = y
    · obtain ⟨x, hx, rfl⟩ := hy
      have e1 := D.W.τ.transport_map 0 ψ hx hx
      refine Eq.trans ?_ (D.W.τ.transport_map 0 (restrψ S (gset S (n + 1) P) ψ) hx hx).symm
      exact (ite_eq_left (him.subset ⟨x, hx, rfl⟩)).trans (e1.trans (ite_eq_left hx).symm)
    · exact Eq.trans (ite_eq_right fun h => hy (him.ge h)) (transport_off D.W.τ 0 _ hy).symm

end ActGrid

/-- Data with equal numbers `ε_V`, `t`. -/
lemma recast_data {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
    {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
    {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr]
    {𝓛 : Set Pr} {κ E₀ εV εV' t t' : ℝ} (d : FluctData G S n Λ Sb 𝓛 ℂ PEmpty.{1} κ E₀ εV' t') (h : εV' = εV) (ht : t' = t) :
    ∃ d₁ : FluctData G S n Λ Sb 𝓛 ℂ PEmpty.{1} κ E₀ εV t, d₁.χ = d.χ ∧ d₁.V = d.V ∧
      ∀ Z Φ l, A.actH d₁ ∅ Z Φ l = A.actH d ∅ Z Φ l := by
  subst h ht
  exact ⟨d, rfl, rfl, fun _ _ _ => rfl⟩

/-! ### Two steps -/

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}

section Pairs

omit [NeZero N] in
/-- The values of the restriction of a pair. -/
lemma restr_vals {S : SeqDom} {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (q : PairOn (N := N) S Y) (b : XBonds S X) :
    (restrictPairTo S Y X q).1 b = q.1 ⟨b.1, bond_mem_of_subset S hXY b⟩ ∧
      (restrictPairTo S Y X q).2 b = q.2 ⟨b.1, bond_mem_of_subset S hXY b⟩ :=
  ⟨dite_eq_left (bond_mem_of_subset S hXY b), dite_eq_left (bond_mem_of_subset S hXY b)⟩

/-- The restrictions of corresponding pairs correspond. -/
lemma pairCorr_restrict {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} {τ : GridMap 𝒢.S 𝒢'.S n X₀} {X Y : Set 𝒢.Tr}
    {X' Y' : Set 𝒢'.Tr} (hXY : X ⊆ Y) (hXY' : X' ⊆ Y') {q : PairOn (N := N) 𝒢.S Y} {q' : PairOn (N := N) 𝒢'.S Y'}
    (h : PairCorr 𝒢 𝒢' τ q q') : PairCorr 𝒢 𝒢' τ (restrictPairTo 𝒢.S Y X q) (restrictPairTo 𝒢'.S Y' X' q') := fun μ x hb hb' => by
  obtain ⟨h1, h2⟩ := restr_vals hXY q ⟨(μ, x), hb⟩
  obtain ⟨h1', h2'⟩ := restr_vals hXY' q' ⟨(τ.σ μ, τ.map x), hb'⟩
  obtain ⟨e1, e2⟩ := h μ x (bond_mem_of_subset 𝒢.S hXY ⟨(μ, x), hb⟩) (bond_mem_of_subset 𝒢'.S hXY' ⟨(τ.σ μ, τ.map x), hb'⟩)
  exact ⟨h1'.trans (e1.trans h1.symm), h2'.trans (e2.trans h2.symm)⟩

end Pairs

/-- The restrictions of a real pair are real. -/
lemma pairReal_restrict {X Y : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Y} (h : 𝒢.PairReal q) :
    𝒢.PairReal (restrictPairTo 𝒢.S Y X q) := by
  refine ⟨fun b => supportedConfigValue_isGField 𝒢.S G _ q.1 h.1 b.1.1 b.1.2, fun b => ?_⟩
  show formValue 𝒢.S Y q.2 b.1.1 b.1.2 ∈ G.lie
  unfold formValue
  split_ifs with hb
  · exact h.2 ⟨_, hb⟩
  · exact G.zero_mem_lie

section Maps

variable (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **The transports of a pair and of its gauge field are arguments** of the classes of the old terms of the second setting, on `Z'`. -/
def ArgsCarried {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (τ : GridMap 𝒢.S 𝒢'.S n X₀) {Z : Set 𝒢.Tr}
    (Z' : Set 𝒢'.Tr) (q : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N) : Prop :=
  ∀ (q' : PairOn (N := N) 𝒢'.S Z') (U' : SupportedConfig 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S Z') N), PairCorr 𝒢 𝒢' τ q q' →
    RealCorr 𝒢 𝒢' τ U U' → PairArgs 𝒢'.OD 𝒞'.T Z' q' U'

/-- **The classes of the old terms are carried by a grid map** on the domains in `Z`, at the real pairs if the directions are permuted. -/
def SetsCarried {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀)
    (τ : GridMap 𝒢.S 𝒢'.S n X₀) (Z : Set 𝒢.Tr) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y → ∀ Y', IsLocDomain 𝒢'.S j Y' → MapsOnto 𝒢 𝒢' τ Y Y' → ∀ q ∈ (𝒞.T j).dom.set Y,
    τ.σ = 1 ∨ 𝒢.PairReal q → ∀ q' : PairOn (N := N) 𝒢'.S Y', PairCorr 𝒢 𝒢' τ q q' → q' ∈ pairSpace₂ 𝒢'.Q j Y' α₀ α₁ → q' ∈ (𝒞'.T j).dom.set Y'

/-- The classes of the full families are carried by every grid map. -/
theorem setsCarried_of_isFull {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}
    (h : ∀ j, (𝒞'.T j).IsFull) (τ : GridMap 𝒢.S 𝒢'.S n X₀) (Z : Set 𝒢.Tr) : SetsCarried 𝒞 𝒞' τ Z :=
  fun j _ _ _ _ _ Y' _ _ _ _ _ _ _ hq' => ((h j).set_eq Y').ge hq'

/-- **`eq:potentials-transported`**: `𝐕(τ(Y); τ_*q, τ_*A) = 𝐕(Y; q, A)` for the domains `Y ∈ 𝐃_n` with `Y^∼ ⊆ Z`, `Z ⊆ W` a polymer,
the pairs `q` on `Z` with a representative which are arguments of the classes of the old terms, as their transports are, and the real functions `A`. -/
def PotsCorr (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}
    (τ : GridMap 𝒢.S 𝒢'.S n X₀) : Prop :=
  ∀ (Br : ℝ) (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ a₀ a₁, X.Radii Br a₀ a₁ →
    ∀ Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx, (scaleGrid 𝒢.S (n + 1)).Conn Z → Z ⊆ W → ∀ Z' : Set 𝒢'.Tr, 𝒢'.ZCond Z' →
      MapsOnto 𝒢 𝒢' τ (X.gs Z) Z' → ∀ (Y : Set 𝒢.Tr) (Y' : Set 𝒢'.Tr), 𝒢.YIn Y (X.gs Z) → 𝒢'.YIn Y' Z' → MapsOnto 𝒢 𝒢' τ Y Y' →
        ∀ q U A' K ψ p, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p → PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U →
          ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' → (∀ U', RealCorr 𝒢 𝒢' τ U U' → PairArgs 𝒢'.OD 𝒞'.T Z' q' U') →
          τ.σ = 1 ∨ 𝒢.PairReal q → ∀ A A'', 𝒢.IsRealField 𝒞.g 𝔫.εf A → 𝒢'.IsRealField 𝒞'.g 𝔫.εf A'' → FieldCorr 𝒢 𝒢' τ Y A A'' →
            (𝒱.Vp 𝒢' 𝒞' Y' (restrictPairTo 𝒢'.S Z' Y' q')).V A'' = (𝒱.Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S (X.gs Z) Y q)).V A

/-- **The potentials of `prop:localised-action` are transported** if the terms of the old action and the couplings correspond. -/
theorem potsCorr_of_terms {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF)
    (τ : GridMap 𝒢.S 𝒢'.S n (gfine 𝒢.S (n + 1) W)) (hg : 𝒞'.g = 𝒞.g) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j)
    (hQ : 𝒢'.Q.Br = 𝒢.Q.Br) (hT : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ (X.gs W)) : PotsCorr (𝒞' := 𝒞') X 𝒱 W τ := by
  intro Br hBr hBrQ a₀ a₁ hr Z hZc hZW Z' hZ' hZZ Y Y' hY hY' hYY q U A' K ψ p h ha q' hqq ha' hσ A A'' hA hA'' hAA
  have hYW : Y ⊆ X.gs W := (Set.subset_union_left.trans hY.2).trans (gset_mono hZW)
  exact ((((𝒱.clauses 𝒢).2.2.1 𝒞 Br hBr hBrQ a₀ a₁ (hr.loc hBr) (X.gs Z) (X.zcond (hZW.trans hW) hZc) Y hY).1 q U A' K ψ p h
    (ha.anti (Set.subset_union_left.trans hY.2)) A hA.1).2.2.2 𝒢' 𝒞' hg hβ hQ (τ.restrict (Set.preimage_mono (gset_mono hZW))) Z' Y' hσ hZ' hY' hZZ hYY
      (fun j h1 h2 X₁ hX₁ => hT j h1 h2 X₁ (hX₁.trans hYW)) q' hqq
      (fun U' hU => (ha' U' hU).anti (Set.subset_union_left.trans hY'.2)) A'' hA''.1 hAA)

/-- **The hypotheses of `prop:activity-locality`** (see the module documentation). -/
structure StepMap (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) where
  sub : W ⊆ X.ΛF
  τ : GridMap 𝒢.S 𝒢'.S n (gfine 𝒢.S (n + 1) W)
  sub' : ∀ x ∈ gfine 𝒢.S (n + 1) W, 𝒢'.S.ef (τ.map x) ∈ 𝒢'.Λ
  Br_eq : 𝒢'.Q.Br = 𝒢.Q.Br
  g_eq : 𝒞'.g = 𝒞.g
  cut : ∀ μ y y', (μ, y) ∈ 𝒢.bs → levelPoint 𝒢.S n y ∈ X.gs W → levelPoint 𝒢.S n (y + unit _ μ) ∈ X.gs W →
    τ.map (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y) = SFCov.ups (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y' →
      X'.cut.χ (τ.σ μ, y') = X.cut.χ (μ, y)
  pots : PotsCorr (𝒞' := 𝒞') X 𝒱 W τ

variable {X X' 𝒱}

namespace StepMap

variable {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X' 𝒱 W)

/-- The two walk settings with the grid map. -/
def D : ActGrid X.A X'.A W where
  hk := StepGrid.k_same 𝒢 𝒢'
  hL := StepGrid.L_same 𝒢 𝒢'
  hmM := StepGrid.mM_same 𝒢 𝒢'
  wide := 𝒢.wide
  wide' := 𝒢'.wide
  R4 := (by norm_num : 4 ≤ 27).trans 𝒢.step.sep
  R4' := (by norm_num : 4 ≤ 27).trans 𝒢'.step.sep
  τ := m.τ
  sub := fun _ hx => X.inner.sub (X.gset_ΛF.subset (gset_mono m.sub hx))
  sub' := fun x hx => X'.inner.sub (m.sub' x hx)
  RW_ge := X.walks.1
  mw_ge := X.walks.2.1
  hΩ := 𝒢.step.empty _ (Nat.lt_succ_self _)
  hΩ' := 𝒢'.step.empty _ (Nat.lt_succ_self _)
  RX_ge := X.walks.2.2.1
  RWX := X.walks.2.2.2.1
  γ_pos := X.dom.2.2.2.2.2.1
  γr_pos := X.walks.2.2.2.2

/-- The image of a set of cubes in `W`. -/
abbrev im (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Finset (scaleGrid 𝒢'.S (n + 1)).Idx := Z.image (m.D.φ (n + 1))

/-- The images lie in `Λ'`. -/
lemma im_sub {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) : m.im Z ⊆ X'.ΛF := fun C hC => by
  have h1 := (refSite_mem_gfine 𝒢'.S 𝒢'.step.lt_k (m.im W) C).2 (Finset.image_subset_image hZ hC)
  obtain ⟨x, hx, he⟩ := m.D.image_gfine.ge h1
  refine (refSite_mem_gfine 𝒢'.S 𝒢'.step.lt_k X'.ΛF C).1 ?_
  show 𝒢'.S.ef _ ∈ gset 𝒢'.S (n + 1) X'.ΛF
  rw [X'.gset_ΛF, ← he]
  exact m.sub' x hx

/-- The images of the polymers are polymers. -/
lemma im_conn {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) :
    (scaleGrid 𝒢'.S (n + 1)).Conn (m.im Z) ↔ (scaleGrid 𝒢.S (n + 1)).Conn Z := m.D.isoP.conn_iff hZ

include m in
lemma gs_sub {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) : X.gs Z ⊆ 𝒢.Λ :=
  (gset_mono (hZ.trans m.sub)).trans X.gset_ΛF.subset

lemma gs_sub' {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) : X'.gs (m.im Z) ⊆ 𝒢'.Λ :=
  (gset_mono (m.im_sub hZ)).trans X'.gset_ΛF.subset

/-- The sets of the bonds correspond on `Z`. -/
lemma corr {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) : (m.D.restr hZ).W.inn.SbCorr 𝒢.bs 𝒢'.bs := by
  have h := (m.D.restr hZ).sbCorr X.inner.sub X'.inner.sub (m.gs_sub hZ) (m.gs_sub' hZ)
  rwa [← X.bs_eq, ← X'.bs_eq] at h

/-- **The transport `τ_*q` of a pair on `Z ⊆ W`.** -/
def push {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) (q : PairOn (N := N) 𝒢.S (X.gs Z)) :
    PairOn (N := N) 𝒢'.S (X'.gs (m.im Z)) := (m.D.restr hZ).push q

lemma push_corr {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) (q : PairOn (N := N) 𝒢.S (X.gs Z)) :
    PairCorr 𝒢 𝒢' m.τ q (m.push hZ q) := fun μ x h h' =>
  GridMaps.WGrid.pairPush_corr (G := (m.D.restr hZ).W) (X := gset 𝒢.S (n + 1) Z) (X' := gset 𝒢'.S (n + 1) (m.im Z))
    Set.Subset.rfl (m.D.restr hZ).image_gfine q μ x h h'

/-- **A pair which corresponds to `q` is `τ_*q`**: every bond of `τ(Z)` is an image. -/
lemma eq_push {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {q : PairOn (N := N) 𝒢.S (X.gs Z)}
    {q' : PairOn (N := N) 𝒢'.S (X'.gs (m.im Z))} (h : PairCorr 𝒢 𝒢' m.τ q q') : q' = m.push hZ q := by
  have him : (m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z = gfine 𝒢'.S (n + 1) (m.im Z) := (m.D.restr hZ).image_gfine
  have key : ∀ b : XBonds 𝒢'.S (X'.gs (m.im Z)), q'.1 b = (m.push hZ q).1 b ∧ q'.2 b = (m.push hZ q).2 b := by
    rintro ⟨⟨μ', y⟩, hb⟩
    obtain ⟨x, hx, rfl⟩ := him.ge hb.1
    obtain ⟨μ, rfl⟩ := m.τ.σ.surjective μ'
    have hbx : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) := by
      refine (GridMaps.WGrid.supportBond_map_iff (G := (m.D.restr hZ).W) (W := gfine 𝒢.S (n + 1) Z) Set.Subset.rfl hx μ).1 ?_
      rw [him]; exact hb
    obtain ⟨h1, h2⟩ := h μ x hbx hb
    obtain ⟨h3, h4⟩ := m.push_corr hZ q μ x hbx hb
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  exact Prod.ext (funext fun b => (key b).1) (funext fun b => (key b).2)

/-- A gauge field on `τ(Z)` which corresponds to `U` is `τ_*U`. -/
lemma eq_push_real {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    (A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ) {U' : SupportedConfig 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) N}
    (h : RealCorr 𝒢 𝒢' m.τ U U') : U' = (m.push hZ (U, A')).1 :=
  congrArg Prod.fst (m.eq_push hZ (q := (U, A')) (q' := (U', (m.push hZ (U, A')).2)) fun μ x hb hb' =>
    ⟨h μ x hb hb', (m.push_corr hZ (U, A') μ x hb hb').2⟩)

/-- **The transported representative**: `τ_*q` satisfies (i)-(iv) of `def:pair-space` on `τ(Z)` with the same radii ("the pairs" in
the proof of `prop:activity-locality`). -/
theorem rep_map (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb) (hM : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM)
    {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁)
    (hc0 : (𝒢.S.L : ℝ) ^ 2 * a₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose)
    (hc1 : (𝒢.S.L : ℝ) * a₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose) {q : PairOn (N := N) 𝒢.S (X.gs Z)}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N} {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ}
    {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (hr : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) :
    𝒢'.StepRep Br hBr (X'.gs (m.im Z)) a₀ a₁ (m.push hZ q) (m.push hZ (U, A')).1 (m.push hZ (U, A')).2
      (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
      ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
      (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ))) := by
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  have hj' : n < 𝒢'.S.k := 𝒢'.step.lt_k
  have hL28 : 28 ≤ 𝒢.S.L := (by norm_num : 28 ≤ 49).trans X.L49
  have hmcM : 𝒢.Q.mc + 1 ≤ 𝒢.S.mM := by
    refine (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 (le_trans ?_ hM)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hmT : 𝒢.S.mM ≤ 𝒢'.S.mT := (StepGrid.mM_same 𝒢 𝒢').symm.le.trans 𝒢'.S.mM_le
  have hmc' : 𝒢.Q.mc ≤ 𝒢'.S.mT := (Nat.le_succ _).trans (hmcM.trans hmT)
  have hQ' : 𝒢'.Q.withBr Br hBr = (𝒢.Q.withBr Br hBr).transport 𝒢'.S (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hmc' :=
    congrArg (fun Q => PairSetting.withBr Q Br hBr) (StepGrid.Q_eq (𝒢 := 𝒢) (𝒢' := 𝒢') m.Br_eq hmc')
  have hhS : hS 𝒢.S = hS R₀ := by
    have h1 := SequenceAverages.L_eq 𝒢.S
    have h2 := SequenceAverages.L_eq R₀
    have h3 := 𝒢.L_eq
    omega
  have hH' : Blocks.half 𝒢.S.L (𝒢.S.mM + (n + 1)) = Blocks.half 𝒢'.S.L (𝒢'.S.mM + (n + 1)) := by
    rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']
  obtain ⟨C, hC, hZe⟩ := cubes_odd (isCubeUnion_gset hj Z) rfl
  obtain ⟨C₂, hC₂, hZe'⟩ := cubes_odd (isCubeUnion_gset hj' (m.im Z)) hH'
  have hNj := StepGrid.four_lt 𝒢 hj
  have hNj' : 4 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢'.S := by
    rw [← StepGrid.L_same 𝒢 𝒢']; exact StepGrid.four_lt 𝒢' hj'
  have hwide : ∀ 𝒦 : SeqDom, 10 * 𝒦.L ^ 𝒦.mM < 𝒦.L ^ 𝒦.mT → 𝒦.L = 𝒢.S.L → 𝒦.mM = 𝒢.S.mM →
      10 * 𝒢.S.L ^ 𝒢.Q.mc < 𝒢.S.L ^ 𝒦.mT := fun 𝒦 h e1 e2 => by
    rw [e1, e2] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right 𝒢.S.Lpos ((Nat.le_succ _).trans hmcM))).trans_lt h
  have hMesh : 𝒢.S.L * 𝒢.Q.P.R₂ * 𝒢.S.L ^ 𝒢.Q.P.m₁ ≤ 𝒢.S.L ^ 𝒢.Q.mc := by
    have h := 𝒢.Q.isMc.1.L_mul_R₂_mul_M₁_le
    rw [𝒢.Q.layer_R₂, 𝒢.Q.layer_M₁] at h
    exact_mod_cast h
  have hϱ27 : 𝒢.Q.P.ϱ ≤ ((27 * 𝒢.S.L ^ 𝒢.Q.mc : ℕ) : ℝ) := by
    push_cast
    exact hϱ.trans 𝒢.Q.isMc.1.ϱb_le
  have hmM2 : 2 ≤ 𝒢.S.mM := by
    by_contra h
    have h1 : 𝒢.S.L ^ 𝒢.S.mM ≤ 𝒢.S.L ^ 1 := Nat.pow_le_pow_right 𝒢.S.Lpos (by omega)
    have h2 : 2 * (27 + 𝒢.S.L) * 1 ≤ 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ 𝒢.S.Lpos)
    rw [pow_one] at h1
    omega
  have hSz := GridMaps.WGrid.sizesA (m.D.restr hZ).W 𝒢.wide 𝒢'.wide (StepGrid.mM_same 𝒢 𝒢') hL28 hmM2 hM 𝒢.Q.m₁_le
  have hv : (m.D.restr hZ).W.τ.isId = false → ∀ μ, ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ) ∣ (m.D.restr hZ).W.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (Nat.le_succ _))).trans ((m.D.restr hZ).τ.v_dvd h μ)
  have hlat : ∀ y ∈ (m.D.restr hZ).W.X, (∀ μ, boxWidth 𝒢.S (n + 1) ∣ ((m.D.restr hZ).W.τ.map y μ).val) →
      ∀ μ, boxWidth 𝒢.S (n + 1) ∣ (y μ).val := fun y hy h μ => by
    have e : boxWidth 𝒢.S (n + 1) = 𝒢.S.L ^ (𝒢.S.mM + n + 1) := by unfold boxWidth; rw [← pow_add, add_assoc]
    have h1 := h ((m.D.restr hZ).τ.σ μ)
    rw [e] at h1 ⊢
    have hN' : 𝒢.S.L ^ (𝒢.S.mM + n + 1) ∣ SequenceAverages.N0 𝒢'.S := by
      rw [← StepGrid.L_same 𝒢 𝒢', ← StepGrid.mM_same 𝒢 𝒢']; exact StepGrid.pow_dvd_N0 𝒢'.S hj' le_rfl
    have hm := (m.D.restr hZ).τ.val_modEq dvd_rfl (StepGrid.pow_dvd_N0 𝒢.S hj le_rfl) hN' hy μ
    exact Int.natCast_dvd_natCast.1 ((Int.ModEq.dvd_iff hm).1 (Int.natCast_dvd_natCast.2 h1))
  have h := GridMaps.WGrid.rep_push (G := (m.D.restr hZ).W) (Q := 𝒢.Q.withBr Br hBr) (Q' := 𝒢'.Q.withBr Br hBr)
    (X := X.gs Z) (X' := X'.gs (m.im Z)) hGc hconn hh hhS (StepGrid.mM_same 𝒢 𝒢') hmc' hQ'
    (good_of_same hP₀ 𝒢.L_eq 𝒢.numbers.P_eq) (hPG.dev.same 𝒢.numbers.P_eq 𝒢.L_eq) hmcM hv le_rfl
    (fun i _ hi => hSz.mono hi) hMesh hϱ27 (hwide 𝒢.S 𝒢.wide rfl rfl)
    (hwide 𝒢'.S 𝒢'.wide (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢')) hC hC₂ hZe hZe' Set.Subset.rfl
    (m.D.restr hZ).image_gfine hNj hNj' (StepGrid.boxWidth_same _) (StepGrid.boxWidth_odd _) (StepGrid.boxWidth_dvd hj') hlat
    (StepGrid.boxSide_same _) (r := (U, A')) hr.rep hr.boxes hr.div hr.skew
    ((rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.2 𝒢.S (𝒢.Q.withBr Br hBr) 𝒢.L_eq 𝒢.numbers.P_eq hϱ hM h0.le h1 hc0 hc1 hr.rep)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The quadruple of the transported representative** is the transport of the quadruple on `Z`. -/
theorem quad_map {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) (q r : PairOn (N := N) 𝒢.S (X.gs Z))
    (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : Form1 N (SequenceAverages.N0 𝒢.S)) :
    (X'.repQ (m.push hZ q) (m.push hZ r).1 (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
        ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
        (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ)))).EqOn
      ((m.D.restr hZ).W.τ.transportQuad (gfine 𝒢.S (n + 1) Z) (X.repQ q r.1 K ψ p))
      ((m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z) := by
  obtain ⟨hK, hψ⟩ := (m.D.restr hZ).restr_transport K ψ
  have e : X'.repQ (m.push hZ q) (m.push hZ r).1 (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
        ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
        (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ))) =
      repQuad 𝒢'.S n 𝔫.mw X'.hmw X'.hC (m.push hZ q) (m.push hZ r).1
        (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (restrK 𝒢.S (X.gs Z) K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
        ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (restrψ 𝒢.S (X.gs Z) ψ))
        (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ))) := by
    unfold FluctStep.repQ
    exact congrArg₂ (fun K' ψ' => repQuad 𝒢'.S n 𝔫.mw X'.hmw X'.hC (m.push hZ q) (m.push hZ r).1 K' ψ' _) hK hψ
  rw [e]
  have h1 := fun x (hx : x ∈ gfine 𝒢.S (n + 1) Z) => GridMaps.WGrid.repQuad_push (G := (m.D.restr hZ).W) (X := X.gs Z)
    (X' := X'.gs (m.im Z)) Set.Subset.rfl (m.D.restr hZ).image_gfine q r (restrK 𝒢.S (X.gs Z) K) (restrψ 𝒢.S (X.gs Z) ψ) p hx
  have h2 := fun x (hx : x ∈ gfine 𝒢.S (n + 1) Z) =>
    (m.D.restr hZ).W.τ.transportQuad_map (X.repQ q r.1 K ψ p) hx hx
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((h1 x hx).2.1 hx).2.trans (h2 x hx).2.2.1.symm
  · rintro μ' _ ⟨x, hx, rfl⟩ -
    obtain ⟨μ, rfl⟩ := (m.D.restr hZ).W.τ.σ.surjective μ'
    exact ⟨((h1 x hx).1 μ).trans ((h2 x hx).1 μ).symm, ((h1 x hx).2.2 μ).trans ((h2 x hx).2.2.2 μ).symm⟩
  · rintro μ₁ ν₁ _ ⟨x, hx, rfl⟩ - - -
    obtain ⟨μ, rfl⟩ := (m.D.restr hZ).W.τ.σ.surjective μ₁
    obtain ⟨ν', rfl⟩ := (m.D.restr hZ).W.τ.σ.surjective ν₁
    exact (((h1 x hx).2.1 hx).1 μ ν').trans ((h2 x hx).2.1 μ ν').symm

/-- The radii are radii of the second step. -/
lemma _root_.CoreLean.WalkFamilies.FluctStep.Radii.other {X : FluctStep 𝔫 𝒢 𝒞} (X' : FluctStep 𝔫 𝒢' 𝒞') {Br a₀ a₁ : ℝ}
    (h : X.Radii Br a₀ a₁) : X'.Radii Br a₀ a₁ :=
  ⟨h.pos₀, h.pos₁, by rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']; exact h.sum, h.six, h.two, h.four⟩

/-- **The union of the cubes of `Y` is carried onto that of its image.** -/
lemma maps_fine {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {Y : Finset (scaleGrid 𝒢.S n).Idx}
    (hY : Y ⊆ fineSet 𝒢.step.lt_k Z) (hYZ : gset 𝒢.S n Y ⊆ X.gs Z)
    (hYZ' : gset 𝒢'.S n (Y.image (m.D.φ n)) ⊆ X'.gs (m.im Z)) :
    MapsOnto 𝒢 𝒢' m.τ (gset 𝒢.S n Y) (gset 𝒢'.S n (Y.image (m.D.φ n))) := by
  have hcell := fun c (hc : c ∈ Y) x (hx : x ∈ gfine 𝒢.S (n + 1) Z) => (m.D.restr hZ).mem_cellφ (hY hc) hx
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hc, (hcell c hc x (hYZ hx)).2 hxc⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (m.D.restr hZ).image_gfine.ge (hYZ' hy)
    obtain ⟨c', hc', hxc⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨x, mem_iUnion₂.2 ⟨c, hc, (hcell c hc x hx).1 hxc⟩, rfl⟩

/-- The number `γ` of the walks bounds the radii of the transported representative: `M ≥ L²`. -/
lemma two_le_mM {S : SeqDom} {mc : ℕ} (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) : 2 ≤ S.mM := by
  by_contra h
  have h1 : S.L ^ S.mM ≤ S.L ^ 1 := Nat.pow_le_pow_right S.Lpos (by omega)
  have h2 : 2 * (27 + S.L) * 1 ≤ 2 * (27 + S.L) * S.L ^ mc := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ S.Lpos)
  rw [pow_one] at h1
  omega

/-- **Corresponding fields are transported fields** (`FieldCorr`): the bonds outside `𝖻^*(Λ)` carry the value zero. -/
lemma fieldCorr {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {Y : Finset (scaleGrid 𝒢.S n).Idx}
    (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) (hY' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z)
    (hYZ : gset 𝒢.S n Y ⊆ X.gs Z) {t : ℝ} {B : 𝒢.Fld} (hB : B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) t) {B' : 𝒢'.Fld}
    (hB' : B' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) t)
    (hBB : ∀ b b', (m.D.restr hZ).BRel b b' → B' b'.1 b'.2 = B b.1 b.2) : FieldCorr 𝒢 𝒢' m.τ (gset 𝒢.S n Y) B B' := by
  intro μ y y' h1 h2 h3
  have hn : n ≤ 𝒢.S.k := 𝒢.step.lt_k.le
  have hn' : n ≤ 𝒢'.S.k := 𝒢'.step.lt_k.le
  by_cases hb : (μ, y) ∈ 𝒢.bs
  · obtain ⟨b', hbb⟩ := (m.D.restr hZ).brel_ex X.bs_sub (m.corr hZ) hY (b := (μ, y)) ⟨hb, h1, h2⟩
    obtain ⟨e1, e2⟩ := (m.D.restr hZ).brel_ups hbb
    have e3 : b'.2 = y' := RetainedUnit.ups_injective' _ _ _ n hn' (e2.symm.trans h3)
    have h4 := hBB _ _ hbb
    rw [e1, e3] at h4
    exact h4
  · rw [hB.2.1 μ y fun h => hb h.1]
    refine hB'.2.1 (m.τ.σ μ) y' fun h => hb ?_
    obtain ⟨b, hbb⟩ := (m.D.restr hZ).brel_ex' X'.bs_sub (m.corr hZ) hY' (b' := (m.τ.σ μ, y')) h
    obtain ⟨e1, e2⟩ := (m.D.restr hZ).brel_ups hbb
    obtain ⟨x, hx, l1, -⟩ := (m.D.restr hZ).brel_end hbb
    have hbx : SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2 ∈ gfine 𝒢.S (n + 1) Z := by rw [ups_of_ef hn l1]; exact hx
    have hyx : SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y ∈ gfine 𝒢.S (n + 1) Z := by
      show 𝒢.S.ef _ ∈ gset 𝒢.S (n + 1) Z
      rw [ef_ups hn]
      exact hYZ h1
    have e3 : b.2 = y := RetainedUnit.ups_injective' _ _ _ n hn ((m.D.restr hZ).τ.injOn hbx hyx (e2.trans h3.symm))
    have e4 : b = (μ, y) := Prod.ext (m.τ.σ.injective e1.symm) e3
    exact e4 ▸ ((m.D.restr hZ).brel_mem (m.corr hZ) hbb).1 h.1

/-- **The pair is real, and the averages of the restrictions of a pair on `W` to the polymers `Z ⊆ W` are good on the regions of the walks, where they
read the pair in these regions only**, or the
map has fixed directions. The averages of `sec:averaging` are formed with an order of the directions, and they are carried
by a permutation of the directions where they are good. -/
def PairGood (q : PairOn (N := N) 𝒢.S (X.gs W)) : Prop :=
  m.τ.σ = 1 ∨ 𝒢.PairReal q ∧ ∀ (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (hZ : Z ⊆ W), ∀ x ∈ (m.D.restr hZ).W.inn.X,
    GridMaps.SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (m.D.restr hZ).W.inn.X (pairConfig 𝒢.S (restrictPairTo 𝒢.S (X.gs W) (X.gs Z) q)) x
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1)

/-- **`prop:activity-locality`, the activities**: `𝖧'(τ(Z); τ_*q) = 𝖧(Z; q)` for the polymers `Z ⊆ W` and the pairs `q` on `Z` with a
representative. -/
theorem Hp_push (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb) (hM : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM)
    {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {Br : ℝ} (hBr : 1 ≤ Br)
    (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    (hc0 : (𝒢.S.L : ℝ) ^ 2 * a₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose)
    (hc1 : (𝒢.S.L : ℝ) * a₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose) {q : PairOn (N := N) 𝒢.S (X.gs Z)}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N} {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ}
    {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) (ha : PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U)
    (ha' : PairArgs 𝒢'.OD 𝒞'.T (X'.gs (m.im Z)) (m.push hZ q) (m.push hZ (U, A')).1)
    -- for permuted directions the pair is real, and the averages of the pair are good on the region of the walks
    (hgood : m.τ.σ = 1 ∨ 𝒢.PairReal q ∧ ∀ x ∈ (m.D.restr hZ).W.inn.X, GridMaps.SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (m.D.restr hZ).W.inn.X (pairConfig 𝒢.S q) x
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1)) :
    X'.Hp 𝒱 (m.im_sub hZ) ((m.im_conn hZ).2 hZc) (m.push hZ q) = X.Hp 𝒱 (hZ.trans m.sub) hZc q := by
  have hZc' : (scaleGrid 𝒢'.S (n + 1)).Conn (m.im Z) := (m.im_conn hZ).2 hZc
  have h' := m.rep_map hGc hconn hP₀ hh hPG hϱ hM hZ hBr hr.pos₀ hr.pos₁ hc0 hc1 h
  have hQ' : Br ≤ 𝒢'.Q.Br := by rw [m.Br_eq]; exact hQ
  have e1 := X.Hp_rep 𝒱 (hZ.trans m.sub) hZc (FluctStep.RepFam.one X hBr hQ hr h ha) (mem_univ 0)
  have e1' := X'.Hp_rep 𝒱 (m.im_sub hZ) hZc' (FluctStep.RepFam.one X' hBr hQ' (hr.other X') h' ha') (mem_univ 0)
  refine e1'.trans (Eq.trans ?_ e1.symm)
  obtain ⟨d₁, hχ, hV, hH⟩ := recast_data X'.A ((FluctStep.RepFam.one X' hBr hQ' (hr.other X') h' ha').data 𝒱 (m.im_sub hZ) hZc')
    (εV := 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (t := 𝔫.εf / 𝒞.g)
    (by rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']) (by rw [m.g_eq])
  -- the sums over the coverings correspond
  have T0 := (m.D.restr hZ).sumCorr (d := (FluctStep.RepFam.one X hBr hQ hr h ha).data 𝒱 (hZ.trans m.sub) hZc) (d' := d₁)
    (𝔊₁ := ∅) (𝔊₂ := ∅) X.bs_sub X'.bs_sub (m.corr hZ) (hZ.trans m.sub) (m.im_sub hZ)
    (by rw [Finset.biUnion_empty]; exact Finset.empty_subset _) (by rw [Finset.biUnion_empty, Finset.biUnion_empty, Finset.image_empty])
  have hχT : ∀ b b', (m.D.restr hZ).BRel b b' → b ∈ 𝒢.bs →
      d₁.χ b' = ((FluctStep.RepFam.one X hBr hQ hr h ha).data 𝒱 (hZ.trans m.sub) hZc).χ b := fun b b' hbb hb => by
    obtain ⟨e2, e3⟩ := (m.D.restr hZ).brel_ups hbb
    obtain ⟨x, hx, l1, -⟩ := (m.D.restr hZ).brel_end hbb
    obtain ⟨y, hy, l2, -⟩ := (m.D.restr hZ).brel_end' hbb
    have h4 := m.cut b.1 b.2 b'.2 hb (by rw [l1]; exact gset_mono hZ hx) (by rw [l2]; exact gset_mono hZ hy) e3
    replace h4 : X'.cut.χ (b'.1, b'.2) = X.cut.χ (b.1, b.2) := by rw [e2]; exact h4
    rw [hχ]
    funext M
    show X'.cut.χ b' (𝒞'.g * ‖M‖) = X.cut.χ b (𝒞.g * ‖M‖)
    rw [m.g_eq]
    exact congrFun h4 _
  have hVT : ∀ Y, Meets X.ΛF Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ l ∈ (Set.univ : Set (Fin 0 → ℂ)),
      ∀ B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (𝔫.εf / 𝒞.g), ∀ B' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) (𝔫.εf / 𝒞.g),
      (∀ b b', (m.D.restr hZ).BRel b b' → B' b'.1 b'.2 = B b.1 b.2) → d₁.V (Y.image (m.D.φ n)) l B' =
        ((FluctStep.RepFam.one X hBr hQ hr h ha).data 𝒱 (hZ.trans m.sub) hZc).V Y l B := fun Y hY hYc l _ B hB B' hB' hBB => by
    have hYs : Y ⊆ fineSet 𝒢.step.lt_k Z := subset_fineSet 𝒢.step.lt_k hYc
    have hYi : 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) := FluctStep.yIn_of_covers (X := X) hY.1 (Finset.Subset.refl _) hYc
    have hYc' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z :=
      (T0.coarse_map hYc).subset.trans (Finset.image_subset_image hYc)
    have hYi' : 𝒢'.YIn (gset 𝒢'.S n (Y.image (m.D.φ n))) (X'.gs (m.im Z)) :=
      FluctStep.yIn_of_covers (X := X') (((m.D.restr hZ).isoN.conn_iff hYs).2 hY.1) (Finset.Subset.refl _) hYc'
    have hYZ : gset 𝒢.S n Y ⊆ X.gs Z := Set.subset_union_left.trans hYi.2
    have hYZ' : gset 𝒢'.S n (Y.image (m.D.φ n)) ⊆ X'.gs (m.im Z) := Set.subset_union_left.trans hYi'.2
    have hBr' : 𝒢'.IsRealField 𝒞'.g 𝔫.εf B' :=
      isRealField_of_small 𝒞'.g_pos X.εf_pos (Set.Subset.refl _) (by rw [m.g_eq]; exact hB')
    rw [hV]
    show (X'.Wp 𝒱 (m.im Z) (m.push hZ q) (Y.image (m.D.φ n))).V B' = (X.Wp 𝒱 Z q Y).V B
    unfold FluctStep.Wp
    rw [ite_eq_left hYi, ite_eq_left hYi']
    exact m.pots Br hBr hQ a₀ a₁ hr Z hZc hZ (X'.gs (m.im Z)) (X'.zcond (m.im_sub hZ) hZc') (m.D.restr hZ).image_gfine _ _ hYi hYi'
      (m.maps_fine hZ hYs hYZ hYZ') q U A' K ψ p h ha (m.push hZ q) (m.push_corr hZ q)
      (fun U' hU => (m.eq_push_real hZ A' hU).symm ▸ ha') (hgood.imp_right (·.1)) B B'
      (isRealField_of_small 𝒞.g_pos X.εf_pos (Set.Subset.refl _) hB) hBr' (m.fieldCorr hZ hYc hYc' hYZ hB hB' hBB)
  have T : TermCorr 𝒢.step.lt_k 𝒢'.step.lt_k ((FluctStep.RepFam.one X hBr hQ hr h ha).data 𝒱 (hZ.trans m.sub) hZc) d₁ ∅ ∅
      ((m.D.restr hZ).φ n) ((m.D.restr hZ).ψ n) ((m.D.restr hZ).φ (n + 1)) ((m.D.restr hZ).ψ (n + 1)) Z
      (Z.image ((m.D.restr hZ).φ (n + 1))) (m.D.restr hZ).BRel id :=
    { toSumCorr := T0
      hν := Set.injOn_id _
      h𝔊 := Finset.ext fun g => g.elim
      hD := fun g => g.elim
      χ := hχT
      V := hVT
      X := fun g => g.elim }
  have heq : (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur (m.push hZ (U, A')).1) (X'.repW (m.push hZ q) (m.push hZ (U, A')).1
        (m.push hZ (U, A')).2 (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
        ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
        (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ))))).EqOn
      ((m.D.restr hZ).W.τ.transportQuad (gfine 𝒢.S (n + 1) Z)
        (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur U) (X.repW q U A' K ψ p)))
      ((m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z) := by
    rw [X'.pt_repW h', X.pt_repW h]
    exact m.quad_map hZ q (U, A') K ψ p
  have hact := (m.D.restr hZ).actH_map X.bs_sub X'.bs_sub (m.corr hZ) T X.act X.cond.1 isOpen_univ (X.Ur_mem h.rep.real_mem)
    (X'.Ur_mem h'.rep.real_mem) (w := fun _ => X.repW q U A' K ψ p) analyticOnNhd_const
    (fun _ _ => X.adm_repW (hZ.trans m.sub) hr h) (w' := fun _ => X'.repW _ _ _ _ _ _) analyticOnNhd_const
    (fun _ _ => X'.adm_repW (m.im_sub hZ) (hr.other X') h') (mem_univ (0 : Fin 0 → ℂ)) heq
    (by rw [X.pt_repW h]; exact hgood.imp_right (·.2))
  rw [X'.pt_repW h', X.pt_repW h] at hact
  exact (hH _ _ _).symm.trans hact

end StepMap

end Maps

/-- `𝖤(X)` for corresponding activities on the grids `π_{n+1}` of two sequences (`IdxIso.EX_image`). -/
lemma polyE_image {S S' : SeqDom} {n : ℕ} {φ : (scaleGrid S (n + 1)).Idx → (scaleGrid S' (n + 1)).Idx}
    {ψ : (scaleGrid S' (n + 1)).Idx → (scaleGrid S (n + 1)).Idx} {P : Finset (scaleGrid S (n + 1)).Idx}
    {P' : Finset (scaleGrid S' (n + 1)).Idx} (h : IdxIso (scaleGrid S (n + 1)) (scaleGrid S' (n + 1)) φ ψ P P')
    {W : Finset (scaleGrid S (n + 1)).Idx} (hW : W ⊆ P) {H : Finset (scaleGrid S (n + 1)).Idx → ℂ}
    {H' : Finset (scaleGrid S' (n + 1)).Idx → ℂ}
    (hH : ∀ Z, (scaleGrid S (n + 1)).Conn Z → Z ⊆ W → H' (Z.image φ) = H Z) : polyE S' n H' (W.image φ) = polyE S n H W := by
  -- the sets of the polymers are formed with different instances of decidability
  have key : ∀ (S : SeqDom) (H : Finset (scaleGrid S (n + 1)).Idx → ℂ) (X : Finset (scaleGrid S (n + 1)).Idx)
      (I : DecidablePred fun Z : Finset (scaleGrid S (n + 1)).Idx => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X),
      polyE S n H X = TreeGraph.EX (PolymerGrid.incP (@Finset.filter _ (fun Z : Finset (scaleGrid S (n + 1)).Idx =>
        (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X) I Finset.univ)) Subtype.val (fun Z => H Z.1) X := fun S H X I => by
    unfold polyE
    have e : ∀ P Q : Finset (Finset (scaleGrid S (n + 1)).Idx), P = Q →
        TreeGraph.EX (PolymerGrid.incP P) Subtype.val (fun Z => H Z.1) X =
          TreeGraph.EX (PolymerGrid.incP Q) Subtype.val (fun Z => H Z.1) X := by
      rintro _ _ rfl
      rfl
    exact e _ _ (congrArg (fun J => @Finset.filter _ _ J Finset.univ) (Subsingleton.elim _ I))
  exact (key S' H' (W.image φ) _).trans ((h.EX_image hW hH).trans (key S H W _).symm)

/-- **`prop:activity-locality`(i).** Let `τ` be a grid map on a union `W ⊆ Λ` of cubes of `π_{n+1}` with `τ(W) ⊆ Λ'` between two steps with
the same numbers, with corresponding cut-offs and with `eq:potentials-transported` (`StepMap`; `potsCorr_of_terms` gives it from the
terms of the old action). For a small number `γ` of the walks, a pair `q` of the space of `W` which is an argument of the classes of the old
terms, as its transport is, and a pair `q'` on `τ(W)` with the values
of `q` at the corresponding bonds: `q'` belongs to the space of `τ(W)` with the same radii; `𝖧'(τ(Z); q') = 𝖧(Z; q)` for the
polymers `Z ⊆ W`; and `𝖤'(τ(W); q') = 𝖤(W; q)`. -/
theorem activity_locality (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) : ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X' 𝒱 W) {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br →
      ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T (X.gs W) q U →
      ∀ q' : PairOn (N := N) 𝒢'.S (X'.gs (m.im W)), PairCorr 𝒢 𝒢' m.τ q q' → ArgsCarried 𝒞' m.τ (X'.gs (m.im W)) q U → m.PairGood q →
      q' ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) (X'.gs (m.im W)) a₀ a₁ ∧
      (∀ Z (hZ : Z ⊆ W) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z),
        X'.Hp 𝒱 (m.im_sub hZ) ((m.im_conn hZ).2 hZc) (restrictPairTo 𝒢'.S (X'.gs (m.im W)) (X'.gs (m.im Z)) q') =
          X.Hp 𝒱 (hZ.trans m.sub) hZc (restrictPairTo 𝒢.S (X.gs W) (X.gs Z) q)) ∧
      X'.Ep 𝒱 (m.im_sub (Finset.Subset.refl W)) q' = X.Ep 𝒱 m.sub q := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  have hc := (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.1
  refine ⟨min (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose (Real.log (1 + r) / 3), lt_min hc
    (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 hγ hϱ hM W m Br hBr hQ a₀ a₁ hR q U A' hrep ha q' hqq hca hgood
  have hγc := hγ.trans (min_le_left _ _)
  have hγr := hγ.trans (min_le_right _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, e_ϱ, -⟩ := id 𝒢.numbers.P_eq
  have hϱ' : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [𝒢.numbers.layer_eq, e_ϱ]; exact hϱ
  have hM' : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by rw [𝒢.L_eq, 𝒢.mM_eq, 𝒢.numbers.mc_eq]; exact hM
  have hL1 : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hmM2 := StepMap.two_le_mM hM'
  have hs := (hR.le_gamma hBr).1
  have h0 := hR.pos₀
  have h1 := hR.pos₁
  have hB0 : 0 ≤ Br * a₀ := mul_nonneg (zero_le_one.trans hBr) h0.le
  have hM0 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by positivity
  have hBa : a₀ ≤ Br * a₀ := le_mul_of_one_le_left h0.le hBr
  have p0 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (Br * a₀) := mul_nonneg hM0 hB0
  have p1 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM * a₁ := mul_nonneg hM0 h1.le
  have hc0 : (𝒢.S.L : ℝ) ^ 2 * a₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose := by
    have h2 := mul_le_mul (pow_le_pow_right₀ hL1 hmM2) hBa h0.le hM0
    linarith only [h2, hs, hγc, p0, p1]
  have hc1 : (𝒢.S.L : ℝ) * a₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose := by
    have h2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by omega : 𝒢.S.mM ≠ 0)) h1.le
    linarith only [h2, hs, hγc, p0, p1]
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hrad := hR.radii_of hBr
  have hac := hca q' (m.push (Finset.Subset.refl W) (U, A')).1 hqq fun μ x h h' => (m.push_corr (Finset.Subset.refl W) (U, A') μ x h h').1
  have key : ∀ Z (hZ : Z ⊆ W) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z),
      X'.Hp 𝒱 (m.im_sub hZ) ((m.im_conn hZ).2 hZc) (restrictPairTo 𝒢'.S (X'.gs (m.im W)) (X'.gs (m.im Z)) q') =
        X.Hp 𝒱 (hZ.trans m.sub) hZc (restrictPairTo 𝒢.S (X.gs W) (X.gs Z) q) := fun Z hZ hZc => by
    obtain ⟨K, ψ, p, h⟩ := hR.exists_stepRep hBr hr hγr (hrep.restrict (gset_mono hZ) hj)
    have hZ' := gset_mono (S := 𝒢'.S) (n := n + 1) (Finset.image_subset_image (f := m.D.φ (n + 1)) hZ)
    have e1 := m.eq_push hZ (pairCorr_restrict (gset_mono hZ) hZ' hqq)
    have e2 := congrArg Prod.fst (m.eq_push hZ (pairCorr_restrict (gset_mono hZ) hZ' (m.push_corr (Finset.Subset.refl W) (U, A'))))
    have h3 := (hac.anti hZ').restrict hZ'
    have h4 := (congrArg (fun V => PairArgs 𝒢'.OD 𝒞'.T (X'.gs (m.im Z)) (restrictPairTo 𝒢'.S (X'.gs (m.im W)) (X'.gs (m.im Z)) q') V) e2).mp h3
    rw [e1] at h4 ⊢
    exact m.Hp_push hGc hconn hP₀ hh hPG hϱ' hM' hZ hZc hBr hQ hrad hc0 hc1 h ((ha.anti (gset_mono hZ)).restrict (gset_mono hZ)) h4 (hgood.imp_right fun g => ⟨pairReal_restrict g.1, g.2 Z hZ⟩)
  refine ⟨?_, key, ?_⟩
  · obtain ⟨K, ψ, p, h⟩ := hR.exists_stepRep hBr hr hγr hrep
    have h' := m.rep_map hGc hconn hP₀ hh hPG hϱ' hM' (Finset.Subset.refl W) hBr h0 h1 hc0 hc1 h
    rw [m.eq_push (Finset.Subset.refl W) hqq]
    exact ⟨_, _, h'.rep⟩
  · have hE : ∀ Z, (scaleGrid 𝒢.S (n + 1)).Conn Z → Z ⊆ W →
        X'.HW 𝒱 (m.im_sub (Finset.Subset.refl W)) q' (m.im Z) = X.HW 𝒱 m.sub q Z := fun Z hZc hZ => by
      unfold FluctStep.HW
      refine Eq.trans (dite_eq_left ⟨(m.im_conn hZ).2 hZc, Finset.image_subset_image hZ⟩) (Eq.trans ?_ (dite_eq_left ⟨hZc, hZ⟩).symm)
      exact key Z hZ hZc
    unfold FluctStep.Ep
    exact polyE_image m.D.isoP (Finset.Subset.refl W) hE

end WalkFamilies
end CoreLean
