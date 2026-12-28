module

public import CoreLean.GaugePath
public import CoreLean.PairManifoldHolo
public import CoreLean.StepActRepHolo

@[expose] public section

/-! # `thm:fluctuation-integral`(ii) and the last statement on the space: the functions `𝖤(X; ·)`

BALABAN_CORE.tex, proof of `thm:fluctuation-integral`, "Complex gauge transformations" and "The functions `𝖤(X)` at the pairs of
the space": for a polymer `Z ⊆ X` the restriction of a pair of `𝔘^c_{n+1}(X; α_{0,n+1}, α_{1,n+1})` to the bonds of `Z` belongs to
the space of `Z` (`lem:restriction`), and `𝖤(X; q)` is the function `eq:polymer-logarithm` of the activities `𝖧(Z; q|_Z)`.
* `polyE_congr`, `polyE_le`, `polyE_analytic`: `eq:polymer-logarithm`;
* `PairSpaceRep.restrict`, `restrC`, `mkPair_restr`: the restriction of a representative, and in the coordinates;
* `space_sub_manifold`: the space lies in the manifold of the pairs;
* `FluctStep.Ep`, `Ep_le`, `Ep_gauge`, `Ep_bg`: `𝖤(X; ·)`, its bound, its invariance under the gauge transformations with
  values in `G`, and its value at the background;
* `Ep_analyticAt`; `fluctuation_space`: the properties (ii) and (iii) of `𝖧(Z; ·)` and `𝖤(X; ·)` on the spaces. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N]

/-! ### The logarithm of a polymer sum -/

lemma polyE_congr {S : SeqDom} {n : ℕ} {H H' : Finset (scaleGrid S (n + 1)).Idx → ℂ} {W : Finset (scaleGrid S (n + 1)).Idx}
    (h : ∀ Z, (scaleGrid S (n + 1)).Conn Z → Z ⊆ W → H Z = H' Z) : polyE S n H W = polyE S n H' W := by
  unfold polyE
  refine congrArg (fun K => TreeGraph.EX _ Subtype.val K W) (funext fun Z => ?_)
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 Z.2).2
  exact h Z.1 h1 h2

theorem polyE_le {S : SeqDom} {n : ℕ} {H : Finset (scaleGrid S (n + 1)).Idx → ℂ} {κr ε : ℝ}
    (hκr : PolymerGrid.kappa2 ≤ κr) (hε0 : 0 ≤ ε) (hε : ε ≤ PolymerGrid.c7 * Real.exp (-3 * κr))
    (hH : ∀ Z, (scaleGrid S (n + 1)).Conn Z → ‖H Z‖ ≤ ε * Real.exp (-(κr * (scaleGrid S (n + 1)).d Z ∅)))
    (W : Finset (scaleGrid S (n + 1)).Idx) :
    ‖polyE S n H W‖ ≤ PolymerGrid.C7 * ε * Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d W ∅)) := by
  have hP : ∀ Z ∈ Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ W, PolymerGrid.IsConn Z :=
    fun Z hZ => (Finset.mem_filter.1 hZ).2.1
  obtain ⟨-, -, -, -, -, -, h4⟩ := PolymerGrid.polymer_logarithm (gridSide_pos S S.mM (n + 1)) _ hP hκr hε0 hε
    (fun Z => H Z.1) fun Z => (hH Z.1 (hP Z.1 Z.2)).trans (le_of_eq (by rw [d_eq_size, neg_mul]))
  refine (h4 W).trans (le_of_eq ?_)
  rw [d_eq_size, neg_mul]

theorem polyE_analytic {S : SeqDom} {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {O : Set V} (hO : IsOpen O)
    {H : V → Finset (scaleGrid S (n + 1)).Idx → ℂ} {κr ε : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr) (hε0 : 0 ≤ ε)
    (hε : ε ≤ PolymerGrid.c7 * Real.exp (-3 * κr))
    (hH : ∀ v ∈ O, ∀ Z, (scaleGrid S (n + 1)).Conn Z → ‖H v Z‖ ≤ ε * Real.exp (-(κr * (scaleGrid S (n + 1)).d Z ∅)))
    {W : Finset (scaleGrid S (n + 1)).Idx}
    (hHa : ∀ Z, (scaleGrid S (n + 1)).Conn Z → Z ⊆ W → AnalyticOnNhd ℂ (fun v => H v Z) O) :
    AnalyticOnNhd ℂ (fun v => polyE S n (H v) W) O := by
  have hP : ∀ Z ∈ Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ W, PolymerGrid.IsConn Z :=
    fun Z hZ => (Finset.mem_filter.1 hZ).2.1
  exact PolymerGrid.EX_analytic (gridSide_pos S S.mM (n + 1)) _ hP hκr hε0 hε hO (H := fun v Z => H v Z.1)
    (fun Z => hHa Z.1 (hP Z.1 Z.2) (Finset.mem_filter.1 Z.2).2.2)
    (fun v hv Z => (hH v hv Z.1 (hP Z.1 Z.2)).trans (le_of_eq (by rw [d_eq_size, neg_mul]))) W

/-! ### The restriction of the representatives -/

section Restrict

variable {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
  {X Y : Set (Tor (ellT S.L S.mT))} {a₀ a₁ g₀ : ℝ} {q : PairOn (N := N) S Y}
  {U : SupportedConfig S (RetainedSmallField.fineSet S Y) N} {A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ}

/-- **`lem:restriction`** at the same scale, with the condition (iv). -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.restrict (h : PairSpaceRep Q j Y a₀ a₁ g₀ q U A') (hXY : X ⊆ Y)
    (hj : j ≤ S.k) : PairSpaceRep Q j X a₀ a₁ g₀ (restrictPairTo S Y X q) (restrictRealTo S Y X U) (restrictFormTo S Y X A') := by
  have h1 := restriction_derived S hXY le_rfl h.derived
  rw [div_self (Lattices.sp_pos (k := S.k) S.Lpos j).ne', one_mul] at h1
  exact (restriction_same S hXY hj h.conditions).toRep h1

/-- The restriction in the coordinates `(A', 𝐉)`. -/
def restrC (hG : G.LieInput) {S : SeqDom} {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) :
    PairTerms.PCX hG S Y →L[ℂ] PairTerms.PCX hG S X :=
  (ContinuousLinearMap.pi fun b : XBonds S X => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S Y => G.lieCSubmodule hG)
    ⟨b.val, bond_mem_of_subset S hXY b⟩).comp (ContinuousLinearMap.fst ℂ _ _)).prod
  (ContinuousLinearMap.pi fun b : XBonds S X => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S Y => G.lieCSubmodule hG)
    ⟨b.val, bond_mem_of_subset S hXY b⟩).comp (ContinuousLinearMap.snd ℂ _ _))

lemma mkPair_restr (hXY : X ⊆ Y) (z : PairTerms.PCX hG S Y) : restrictPairTo S Y X (PairTerms.mkPair hG S U z) =
    PairTerms.mkPair hG S (restrictRealTo S Y X U) (restrC hG hXY z) := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · have h1 : restrictRealTo S Y X U b = U ⟨b.val, bond_mem_of_subset S hXY b⟩ :=
      dite_eq_left (bond_mem_of_subset S hXY b)
    have h2 : (restrictPairTo S Y X (PairTerms.mkPair hG S U z)).1 b =
        (PairTerms.mkPair hG S U z).1 ⟨b.val, bond_mem_of_subset S hXY b⟩ := dite_eq_left (bond_mem_of_subset S hXY b)
    rw [h2]
    show _ = expU _ * restrictRealTo S Y X U b
    rw [h1]
    rfl
  · exact dite_eq_left (bond_mem_of_subset S hXY b)

lemma coord_restrict (h : PairSpaceRep Q j Y a₀ a₁ g₀ q U A') (hXY : X ⊆ Y) (hj : j ≤ S.k) :
    (h.restrict hXY hj).coord = restrC hG hXY h.coord := by
  refine Prod.ext (funext fun b => Subtype.ext ?_) (funext fun b => Subtype.ext ?_)
  · exact dite_eq_left (bond_mem_of_subset S hXY b)
  · exact dite_eq_left (bond_mem_of_subset S hXY b)

/-- **The space lies in the manifold of the pairs.** -/
theorem space_sub_manifold (hle : G.carrier ≤ G.complexified) : pairSpace Q j X a₀ a₁ g₀ ⊆ PairManifold S G X := by
  rintro q ⟨U, A', h⟩ b
  refine ⟨?_, h.second_mem b⟩
  rw [h.rep b]
  exact G.complexified.mul_mem (expU_aC_mem_complexified hG S (h.form_mem b)) (hle (h.real_mem b))

end Restrict

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF)

/-- The activities of the polymers in `W` at the restrictions of a pair on `W`. -/
def HW (q : PairOn (N := N) 𝒢.S (X.gs W)) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : ℂ :=
  if h : (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W then
    X.Hp 𝒱 (h.2.trans hW) h.1 (restrictPairTo 𝒢.S (X.gs W) (X.gs Z) q) else 0

/-- **`𝖤(W; q)`** at a pair on the bonds of `W` (the last statement of `thm:fluctuation-integral`). -/
def Ep (q : PairOn (N := N) 𝒢.S (X.gs W)) : ℂ := polyE 𝒢.S n (X.HW 𝒱 hW q) W

lemma eps_nonneg : 0 ≤ X.C₁₁ * 𝔫.εf := by
  obtain ⟨-, h0, h1, -⟩ := X.cond
  exact (mul_nonneg (by norm_num) h0).trans h1

lemma HW_le (q : PairOn (N := N) 𝒢.S (X.gs W)) (Z) :
    ‖X.HW 𝒱 hW q Z‖ ≤ X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  unfold HW
  split_ifs with h
  · exact X.Hp_le 𝒱 _ _ _
  · rw [norm_zero]
    exact mul_nonneg X.eps_nonneg (Real.exp_pos _).le

include X in
lemma kap_le : PolymerGrid.kappa2 ≤ 11 / 10 * κ ∧ κ ≤ 11 / 10 * κ - PolymerGrid.kappa2 := by
  have hk := (kappa_le X.hκ).2
  have hk0 : 0 ≤ PolymerGrid.kappa2 := by unfold PolymerGrid.kappa2; positivity
  constructor <;> linarith only [hk, hk0]

/-- **The bound on the space**: `|𝖤(W; q)| ≤ C₇C₁₁ε^fe^{-κd_{n+1}(W)}`. -/
theorem Ep_le (q : PairOn (N := N) 𝒢.S (X.gs W)) :
    ‖X.Ep 𝒱 hW q‖ ≤ PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d W ∅)) := by
  refine (polyE_le X.kap_le.1 X.eps_nonneg X.thr₁ (fun Z _ => X.HW_le 𝒱 hW q Z) W).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (mul_nonneg (div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le) X.eps_nonneg)
  exact mul_le_mul_of_nonneg_right X.kap_le.2 (Contracted.Grid.d_nonneg _ _)

/-- **`𝖤(W; ·)` is invariant under the gauge transformations with values in `G`**, if the old terms are invariant at all pairs. -/
theorem Ep_gauge (hi : ∀ j, (𝒞.T j).IsInvariant) (q : PairOn (N := N) 𝒢.S (X.gs W)) {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) : X.Ep 𝒱 hW (gaugePair 𝒢.S w q) = X.Ep 𝒱 hW q := by
  refine polyE_congr fun Z hZc hZ => ?_
  unfold HW
  rw [dite_eq_left ⟨hZc, hZ⟩, dite_eq_left ⟨hZc, hZ⟩, restrictPairTo_gaugePair (gset_mono hZ), X.Hp_gauge 𝒱 _ _ hi _ hw]

/-- **`𝖤(W; ·)` is holomorphic along a family of pairs over one gauge field**, given in the coordinates `(A', 𝐉)`, if the activities are. -/
theorem Ep_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {e : V → PairTerms.PCX hG 𝒢.S (X.gs W)} {v₀ : V}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N}
    (hH : ∀ Z (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) (hZ : Z ⊆ W),
      AnalyticAt ℂ (fun v => X.Hp 𝒱 (hZ.trans hW) hZc (PairTerms.mkPair hG 𝒢.S (restrictRealTo 𝒢.S (X.gs W) (X.gs Z) U)
        (restrC hG (gset_mono hZ) (e v)))) v₀) :
    AnalyticAt ℂ (fun v => X.Ep 𝒱 hW (PairTerms.mkPair hG 𝒢.S U (e v))) v₀ := by
  have h1 : ∀ᶠ z in 𝓝 v₀, ∀ Z, (scaleGrid 𝒢.S (n + 1)).Conn Z → Z ⊆ W →
      AnalyticAt ℂ (fun z => X.HW 𝒱 hW (PairTerms.mkPair hG 𝒢.S U (e z)) Z) z := by
    refine Filter.eventually_all.2 fun Z => ?_
    by_cases hZ : (scaleGrid 𝒢.S (n + 1)).Conn Z ∧ Z ⊆ W
    · refine (hH Z hZ.1 hZ.2).eventually_analyticAt.mono fun z hz _ _ => hz.congr (Eventually.of_forall fun z' => ?_)
      unfold HW
      beta_reduce
      rw [dite_eq_left hZ, mkPair_restr (gset_mono hZ.2)]
    · exact Eventually.of_forall fun z h2 h3 => absurd ⟨h2, h3⟩ hZ
  obtain ⟨O, hO, hOo, hOc⟩ := eventually_nhds_iff.1 h1
  exact polyE_analytic hOo X.kap_le.1 X.eps_nonneg X.thr₁ (fun z _ Z _ => X.HW_le 𝒱 hW _ Z)
    (fun Z hZc hZ z hz => hO z hz Z hZc hZ) _ hOc

/-- **The value of `𝖤(W; ·)` at the restriction of the background** is the function of the background. -/
theorem Ep_bg {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r)
    (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N}
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (𝒢.bg (X.gs W)) U 0) : X.Ep 𝒱 hW (𝒢.bg (X.gs W)) = X.E 𝒱 W := by
  refine polyE_congr fun Z hZc hZ => ?_
  unfold HW
  have h1 := h.restrict (gset_mono hZ) 𝒢.step.lt_k
  have e : restrictPairTo 𝒢.S (X.gs W) (X.gs Z) (𝒢.bg (X.gs W)) = 𝒢.bg (X.gs Z) := restrictPairTo_currentPair hG (gset_mono hZ) 𝒢.D.U
  have e0 : restrictFormTo 𝒢.S (X.gs W) (X.gs Z) (0 : XBonds 𝒢.S (X.gs W) → Matrix (Fin N) (Fin N) ℂ) = 0 := by
    funext b
    exact dite_eq_left (bond_mem_of_subset 𝒢.S (gset_mono hZ) b)
  rw [e, e0] at h1
  rw [dite_eq_left ⟨hZc, hZ⟩, e]
  obtain ⟨K, ψ, p, h2⟩ := hR.exists_stepRep hBr hr hγ h1
  exact X.Hp_bg 𝒱 (hZ.trans hW) hZc hBr hQ (hR.radii_of hBr) h2

end FluctStep

/-- **`thm:fluctuation-integral`(ii), (iii) on the space, and the last statement on the space.** For a small number `γ` of the
walks: the activities `𝖧(Z; ·)`, `Z ⊆ Λ`, on `𝔘^c_{n+1}(Z; α_{0,n+1}, α_{1,n+1})`, formed with every `B_r` as in the theorem, are
holomorphic, invariant under the gauge transformations with values in `G`, and under the complex ones along paths in the space;
their value at the background is the activity of (i) if the background is a representative with `A' = 0`; and they satisfy the
bound (iii). The functions `𝖤(X; ·)`, `X ⊆ Λ`, have the same properties, with the bound `C₇C₁₁ε^fe^{-κd_{n+1}(X)}`. The old terms are
given on the whole spaces of pairs. -/
theorem fluctuation_space (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      (∀ j, (𝒞.T j).IsFull) → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br →
      ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → ∀ 𝔇 : Set (PairOn (N := N) 𝒢.S (X.gs W)),
      𝔇 = pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ →
      ∀ (f : PairOn (N := N) 𝒢.S (X.gs W) → ℂ) (f₀ : ℂ) (b₀ : ℝ),
      ((∃ hWc : (scaleGrid 𝒢.S (n + 1)).Conn W, f = X.Hp 𝒱 hW hWc ∧ f₀ = X.H 𝒱 W ∧
          b₀ = X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d W ∅))) ∨
        (f = X.Ep 𝒱 hW ∧ f₀ = X.E 𝒱 W ∧
          b₀ = PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d W ∅)))) →
      HolomorphicOnPairs 𝒢.S G f 𝔇 ∧
      (∀ q, ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        f (gaugePair 𝒢.S w q) = f q) ∧
      (∀ q ∈ 𝔇, ∀ u : ℝ → Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u 0 x ∈ G.carrier) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u t x ∈ G.complexified) →
        (∀ x, ContinuousOn (fun t => (u t x : Matrix (Fin N) (Fin N) ℂ)) (Icc 0 1)) →
        (∀ t ∈ Icc (0 : ℝ) 1, gaugePair 𝒢.S (u t) q ∈ 𝔇) → f (gaugePair 𝒢.S (u 1) q) = f q) ∧
      ((∃ U, PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (𝒢.bg (X.gs W)) U 0) → f (𝒢.bg (X.gs W)) = f₀) ∧
      ∀ q, ‖f q‖ ≤ b₀ := by
  obtain ⟨γ₀, hγ₀, H⟩ := Hp_coords hG hGc hconn R₀ P₀ hP₀
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  refine ⟨min γ₀ (min (1 / 128) (Real.log (1 + r) / 3)), lt_min hγ₀ (lt_min (by norm_num)
    (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num))), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hful hγ hϱ hM W hW Br hBr hQ a₀ a₁ hR 𝔇 h𝔇 f f₀ b₀ hf
  have hi : ∀ j, (𝒞.T j).IsInvariant := fun j => (hful j).inv
  subst h𝔇
  have hγ0 := hγ.trans (min_le_left _ _)
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hman : pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ ⊆ PairManifold 𝒢.S G (X.gs W) := space_sub_manifold X.lieC
  have hγr := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hinv : ∀ q, ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
      f (gaugePair 𝒢.S w q) = f q := by
    rcases hf with ⟨hWc, rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact fun q w hw => X.Hp_gauge 𝒱 hW hWc hi q hw
    · exact fun q w hw => X.Ep_gauge 𝒱 hW hi q hw
  have hholo : HolomorphicOnPairs 𝒢.S G f (pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁) := by
    refine PairTerms.holo_of_coords (hG := hG) hGc fun q hq => ?_
    obtain ⟨U, A', h⟩ := hq
    rcases hf with ⟨hWc, rfl, -, -⟩ | ⟨rfl, -, -⟩
    · obtain ⟨h1, h2⟩ := H X 𝒱 hγ0 hϱ hM hW hWc hBr hQ hR h
      exact ⟨U, h.coord, h.real_mem, h1, h.mkPair_coord, h2 (e := id) analyticAt_id rfl (Eventually.of_forall fun _ => pairArgs_of_isFull _ hful _ _ _)⟩
    · exact ⟨U, h.coord, h.real_mem, hR.form_small hBr (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) h, h.mkPair_coord,
        X.Ep_analyticAt 𝒱 hW (e := id) fun Z hZc hZ =>
          (H X 𝒱 hγ0 hϱ hM (hZ.trans hW) hZc hBr hQ hR (h.restrict (gset_mono hZ) hj)).2 (e := fun v => restrC hG (gset_mono hZ) v)
            ((restrC hG (gset_mono hZ)).analyticAt h.coord) (coord_restrict h (gset_mono hZ) hj).symm
            (Eventually.of_forall fun _ => pairArgs_of_isFull _ hful _ _ _)⟩
  refine ⟨hholo, hinv, fun q hq u hu0 hu huc hup => gauge_path hGc hG hholo hman (fun q _ => hinv q) hq hu0 hu huc hup, ?_, ?_⟩
  · rintro ⟨U, h⟩
    rcases hf with ⟨hWc, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · obtain ⟨K, ψ, p, h1⟩ := hR.exists_stepRep hBr hr hγr h
      exact X.Hp_bg 𝒱 hW hWc hBr hQ (hR.radii_of hBr) h1
    · exact X.Ep_bg 𝒱 hW hBr hQ hR hr hγr h
  · rcases hf with ⟨hWc, rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact fun q => X.Hp_le 𝒱 hW hWc q
    · exact fun q => X.Ep_le 𝒱 hW q

end WalkFamilies
end CoreLean
