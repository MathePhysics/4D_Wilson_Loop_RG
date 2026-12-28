/-
`thm:fluctuation-integral` of BALABAN_CORE.tex: the setting, and the integral at the new background.

* `FluctNums`: the numbers of the theorem; `LAPots`: the potentials of `prop:localised-action` with these numbers;
* `FluctStep`: a setting of the theorem: a setting of `prop:localised-action` with `S = 𝖻^*(Λ)`, the operators of the
  fluctuation activities, the background, and the cut-offs `χ_b(g‖A(b)‖)`;
* `FluctStep.H`: the activities `𝖧(Z)` at the background, `FluctStep.E`: the functions `𝖤(X)`;
* `FluctStep.background_i`: (i), `FluctStep.background_iii`: (iii) at the background, `FluctStep.background_log`: the
  last statement.
-/
module

public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.StepActMeanLog
public import CoreLean.StepActBackground
public import CoreLean.StepActLAData
public import CoreLean.StepActNums

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

section Log

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}

/-- **`𝖤(X)`**, the function `eq:polymer-logarithm` of activities `H(Z)`, `Z ⊆ X`. -/
def polyE (S : SeqDom) (n : ℕ) (H : Finset (scaleGrid S (n + 1)).Idx → ℂ) (X : Finset (scaleGrid S (n + 1)).Idx) : ℂ :=
  TreeGraph.EX (PolymerGrid.incP (Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X)) Subtype.val
    (fun Z => H Z.1) X

/-- The polymers which meet `Λ` contribute to the logarithm by the functions `𝖤(X)`. -/
theorem polyΛ_log (S : SeqDom) (n : ℕ) (Λ : Finset (scaleGrid S (n + 1)).Idx)
    (H : Finset (scaleGrid S (n + 1)).Idx → ℂ) (hH0 : ∀ Z, ¬ MeetsC Λ Z → H Z = 0) {κr ε : ℝ}
    (hκr : PolymerGrid.kappa2 ≤ κr) (hε0 : 0 ≤ ε) (hε : ε ≤ PolymerGrid.c7 * Real.exp (-3 * κr))
    (hH : ∀ Z, (scaleGrid S (n + 1)).Conn Z → ‖H Z‖ ≤ ε * Real.exp (-(κr * (scaleGrid S (n + 1)).d Z ∅))) :
    Cluster.Xi (PolymerGrid.incP (polyΛ Λ)) Finset.univ (fun Z => H Z.1) ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L u) =
          Cluster.Xi (PolymerGrid.incP (polyΛ Λ)) Finset.univ (fun Z => (u : ℂ) * H Z.1)) ∧
        L 1 = ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S (n + 1)).Conn X, polyE S n H X) ∧
      ∀ X, ‖polyE S n H X‖ ≤ PolymerGrid.C7 * ε * Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d X ∅)) := by
  have hs : 0 < gridSide S (S.L ^ S.mM) (n + 1) := gridSide_pos S S.mM (n + 1)
  have hH' : ∀ Z, (scaleGrid S (n + 1)).Conn Z →
      ‖H Z‖ ≤ ε * Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z) := fun Z hZ => by
    refine (hH Z hZ).trans (le_of_eq ?_)
    rw [d_eq_size, neg_mul]
  have hP : ∀ Z ∈ polyΛ (S := S) (n := n) Λ, PolymerGrid.IsConn Z := fun Z hZ => (Finset.mem_filter.1 hZ).2.1
  obtain ⟨h1, ⟨L, hLc, hL0, hLe, hLs⟩, -, -, h2, h3, -⟩ :=
    PolymerGrid.polymer_logarithm hs (polyΛ Λ) hP hκr hε0 hε (fun Z => H Z.1) fun Z => hH' Z.1 (hP Z.1 Z.2)
  have hE : ∀ X, TreeGraph.EX (PolymerGrid.incP (polyΛ Λ)) Subtype.val (fun Z => H Z.1) X = polyE S n H X := fun X => by
    unfold polyE TreeGraph.EX TreeGraph.unionTerm
    refine tsum_congr fun k => congrArg _ ?_
    refine (TreeGraph.union_sum_eq _ PolymerGrid.NotSim H X _).trans
      (Eq.trans (Finset.sum_congr rfl fun Z _ => ?_) (TreeGraph.union_sum_eq _ PolymerGrid.NotSim H X _).symm)
    by_cases hm : ∀ i, MeetsC Λ (Z i)
    · refine ite_congr (propext (and_congr_left fun hX => forall_congr' fun i => ?_)) (fun _ => rfl) fun _ => rfl
      have hi : Z i ⊆ X := hX ▸ Finset.le_sup (f := Z) (Finset.mem_univ i)
      exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1, hi⟩,
        fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1, hm i⟩⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hm
      have h0 : ((TreeGraph.ursS PolymerGrid.NotSim Z : ℂ) * ∏ i, H (Z i)) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hH0 _ hi), mul_zero]
      rw [h0, ite_self, ite_self]
  refine ⟨h1, ⟨L, hLc, hL0, hLe, ?_⟩, fun X => ?_⟩
  · rw [hLs.unique h2]
    refine (Finset.sum_subset (Finset.subset_univ _) fun X _ hX' => TreeGraph.EX_eq_zero _ _ hX').trans ?_
    refine (Finset.sum_filter_of_ne (p := fun X => (scaleGrid S (n + 1)).Conn X) fun X _ hX' => h3 X hX').symm.trans ?_
    exact Finset.sum_congr rfl fun X _ => hE X
  · have hP' : ∀ Z ∈ Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X, PolymerGrid.IsConn Z :=
      fun Z hZ => (Finset.mem_filter.1 hZ).2.1
    obtain ⟨-, -, -, -, -, -, h4⟩ := PolymerGrid.polymer_logarithm hs _ hP' hκr hε0 hε (fun Z => H Z.1)
      fun Z => hH' Z.1 (hP' Z.1 Z.2)
    refine (h4 X).trans (le_of_eq ?_)
    rw [d_eq_size, neg_mul]

/-- `Ξ(∅)` is the sum over all sets of pairwise compatible polymers. -/
lemma Xim_empty {M : ℕ} [NeZero M] (P : Finset (Finset (Fin 4 → ZMod M))) (H : P → ℂ) :
    PolymerGrid.Xim P H ∅ = Cluster.Xi (PolymerGrid.incP P) Finset.univ H := by
  refine (PolymerGrid.Xi_image (f := fun Z : {Z : P // PolymerGrid.Pm P ∅ Z} => Z.1)
    Subtype.val_injective (PolymerGrid.incP P) H).trans (Eq.trans (Finset.sum_congr (PolymerGrid.filter_iff _ fun T => ?_)
      fun _ _ => rfl) (PolymerGrid.Xi_image (f := fun Z : P => Z) Function.injective_id (PolymerGrid.incP P) H).symm)
  refine and_congr_left fun _ => forall_congr' fun Z => forall_congr' fun _ => ?_
  exact ⟨fun _ => ⟨Z, rfl⟩, fun _ => ⟨⟨Z, fun M hM => absurd hM (Finset.notMem_empty M)⟩, rfl⟩⟩

end Log

/-! ### The setting of the theorem -/

/-- **The numbers of `thm:fluctuation-integral`**: those of `prop:localised-action` (`r_M`, `a₈`, `ε^f`, `C₁₀`, `c_sp`,
the number of (vi), `C₁₈`, `q`), the numbers `F`, `m_w`, `γ`, `C_D` of the operators of the activities, and the numbers
`c_A`, `C_A`, `C_r` of `lem:activity-term`. -/
structure FluctNums where
  rM : ℝ
  a₈ : ℝ
  εf : ℝ
  C₁₀ : ℝ
  csp : ℝ
  cly : ℝ
  C₁₈ : ℝ
  q : ℕ
  F : ActNums
  mw : ℕ
  γ : ℝ
  CD : ℝ
  cA : ℝ
  CA : ℝ
  Cr : ℝ

variable {G : GaugeGroup N}

/-- **The potentials of `prop:localised-action`** in all the settings with the given numbers. -/
structure LAPots (𝔫 : FluctNums) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (ν : SettingNumbers)
    (κ mm aV0 aV1 B₃ εBF cloc : ℝ) (k n mM : ℕ) (ρ : RefNumbers) (α₀ α₁ E₀ : ℝ) where
  Vb : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀),
    Set 𝒢.Tr → Potential 𝒢
  Vp : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢
  Vl : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢
  clauses : LAClauses 𝔫.rM 𝔫.a₈ 𝔫.εf 𝔫.C₁₀ 𝔫.csp 𝔫.cly 𝔫.C₁₈ 𝔫.q Vb Vp Vl

/-- The same numbers with the threshold `ε^f`. -/
abbrev FluctNums.withThreshold (𝔫 : FluctNums) (εf : ℝ) : FluctNums := { 𝔫 with εf := εf }

/-- **The potentials of `prop:localised-action` for all the thresholds up to `ε₀`**: one system of functions. -/
structure LAFamily (𝔫 : FluctNums) (ε₀ : ℝ) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (ν : SettingNumbers)
    (κ mm aV0 aV1 B₃ εBF cloc : ℝ) (k n mM : ℕ) (ρ : RefNumbers) (α₀ α₁ E₀ : ℝ) where
  Vb : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀),
    Set 𝒢.Tr → Potential 𝒢
  Vp : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢
  Vl : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (_ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (Y : Set 𝒢.Tr), PairOn (N := N) 𝒢.S Y → Potential 𝒢
  clauses : ∀ εf : ℝ, 0 < εf → εf ≤ ε₀ → LAClauses 𝔫.rM 𝔫.a₈ εf 𝔫.C₁₀ 𝔫.csp 𝔫.cly 𝔫.C₁₈ 𝔫.q Vb Vp Vl

namespace LAFamily

variable {𝔫 : FluctNums} {ε₀ : ℝ} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- The potentials with one threshold. -/
@[reducible] def pots (𝒱 : LAFamily 𝔫 ε₀ hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {εf : ℝ} (h : 0 < εf) (h' : εf ≤ ε₀) :
    LAPots (𝔫.withThreshold εf) hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ :=
  ⟨𝒱.Vb, 𝒱.Vp, 𝒱.Vl, 𝒱.clauses εf h h'⟩

/-- The potentials for the thresholds up to a smaller number. -/
@[reducible] def mono (𝒱 : LAFamily 𝔫 ε₀ hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {ε₁ : ℝ} (h : ε₁ ≤ ε₀) :
    LAFamily 𝔫 ε₁ hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ :=
  ⟨𝒱.Vb, 𝒱.Vp, 𝒱.Vl, fun εf h0 h1 => 𝒱.clauses εf h0 (h1.trans h)⟩

end LAFamily

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **A setting of `thm:fluctuation-integral`** (see the module documentation), with the constant
`C₁₁ = c11n c_A E₀ κ L M C₁₀ q` and the two conditions on the threshold. -/
structure FluctStep (𝔫 : FluctNums) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) where
  hmw : 𝔫.mw ≤ (oldSeq 𝒢.S n).mM
  hC : RetainedBaseCells (oldSeq 𝒢.S n) 𝔫.mw
  A : ActStep hG 𝔫.rM 𝔫.F 𝒢.step.lt_k hmw hC 𝒢.ΩD 𝔫.γ 𝔫.CD
  act : ActConst 𝔫.F N (Module.finrank ℝ (HS hG)) 𝔫.cA 𝔫.CA 𝔫.Cr
  L49 : 49 ≤ 𝒢.S.L
  hκ : kappaL ≤ κ
  hE : 0 ≤ E₀
  C₁₀_pos : 0 < 𝔫.C₁₀
  εf_pos : 0 < 𝔫.εf
  /-- the first two conditions of `eq:activity-conditions` -/
  block : 2 ^ 17 * (4 * κ + 1) ≤ 𝔫.F.δI * (𝒢.S.L : ℝ) ^ 𝒢.S.mM ∧ 𝔫.CA * Real.exp (32 * (4 * κ + 1)) *
    Real.exp (-𝔫.cA * (𝒢.S.L : ℝ) ^ 𝒢.S.mM) ≤ 𝔫.cA * (((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ))⁻¹
  /-- the conditions on the threshold -/
  thr₁ : c11n 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.C₁₀ 𝔫.q * 𝔫.εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ))
  thr₂ : Real.exp (-(𝔫.εf / 𝒞.g) ^ (2 : ℕ) / c11n 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.C₁₀ 𝔫.q) ≤ 𝔫.εf
  /-- the region, with `S = 𝖻^*(Λ)` -/
  inner : IsInner 𝒢.S n 𝒢.Λ
  bs_eq : 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ
  /-- the setting of the bonds at the background, and the background -/
  σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n
  adm : ∀ (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (CA : ℝ),
    A.AdmT W CA 𝒢.D.U (bgW hG (T := walkSeq 𝒢.S n 𝔫.mw hmw hC) 𝒢.D.U)
  bg : A.Bg 𝒢.bs (pt hG 𝒢.D.U (bgW hG (T := walkSeq 𝒢.S n 𝔫.mw hmw hC) 𝒢.D.U)) σ
  /-- the averages of the background form a gauge field, and the radius `r_M` lies within that of the logarithm of `G` -/
  real : σ.IsReal ∧ 0 < 𝔫.rM ∧ ∃ r, G.IsLogRadius r ∧ 𝔫.rM ≤ r / (16 * Lr (hS 𝒢.S))
  cut : StepCut (Bd 𝒢.S n) 𝔫.εf
  /-- the numbers of the walks: their radii reach past the points where the second entry is read, and the grid maps carry
  their families -/
  walks : 30 ≤ 𝔫.F.RW ∧ 4 ≤ 𝔫.mw ∧ 32 * 𝒢.S.L ≤ 𝔫.F.RX ∧ 𝔫.F.RW ≠ 𝔫.F.RX ∧ 0 < 𝔫.F.γr
  /-- the numbers of the local domains -/
  dom : 0 < 𝔫.F.cGam' ∧ 𝔫.F.cGam' ≤ 𝔫.F.cGam ∧ 𝔫.F.cGam ≤ 𝔫.F.cE ∧ 𝔫.F.cE ≤ 𝔫.F.ccube ∧ 𝔫.F.ccube ≤ 1 / 48 ∧ 0 < 𝔫.γ ∧
    0 < 𝔫.F.β ∧ 𝔫.F.β ≤ ν.βd ∧ ν.βd < 1
  lieC : G.carrier ≤ G.complexified
  /-- the pairs of the background are arguments of the classes of the old terms -/
  bgArgs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- The radius of the walks reaches past the points where the second entry is read. -/
lemma hRX (X : FluctStep 𝔫 𝒢 𝒞) : 32 * 𝒢.S.L ≤ 𝔫.F.RX + 9 := X.walks.2.2.1.trans (Nat.le_add_right _ _)

/-- The cubes of `Λ`. -/
def ΛF (_ : FluctStep 𝔫 𝒢 𝒞) : Finset (scaleGrid 𝒢.S (n + 1)).Idx := scaleCubesIn 𝒢.S 𝒢.step.lt_k 𝒢.Λ

lemma gset_ΛF : gset 𝒢.S (n + 1) X.ΛF = 𝒢.Λ := gset_cubesIn 𝒢.step.lt_k X.inner.cubes

/-- `C₁₁`. -/
def C₁₁ (_ : FluctStep 𝔫 𝒢 𝒞) : ℝ := c11n 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.C₁₀ 𝔫.q

/-- **The data of the integral at the background.** -/
def dBg : FluctData G 𝒢.S n X.ΛF 𝒢.bs (Set.univ : Set (Fin 0 → ℂ)) ℂ PEmpty.{1} κ E₀
    (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (𝔫.εf / 𝒞.g) :=
  WalkFamilies.StepGeometry.data 𝒢 𝒢.step.lt_k 𝒞.g_pos X.εf_pos X.cut X.ΛF subset_rfl 𝔫.q Set.univ (fun Y _ => 𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y))
    (fun _ hY _ _ B hB => (((𝒱.clauses 𝒢).1 𝒞 X.bgArgs).2.2 _ (yMeets_gset 𝒢.step.lt_k.le X.gset_ΛF hY) B hB).1)
    (fun _ hY _ _ => ((𝒱.clauses 𝒢).1 𝒞 X.bgArgs).2.1 _ (yMeets_gset 𝒢.step.lt_k.le X.gset_ΛF hY))
    (fun _ _ _ _ => analyticOnNhd_const)

/-- The background quadruple. -/
def qBg : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N :=
  pt hG 𝒢.D.U (bgW hG (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U)

/-- **The activity `𝖧(Z)` at the background** (`def:fluctuation-activities`(v)). -/
def H (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : ℂ := X.A.actH (X.dBg 𝒱) ∅ Z X.qBg 0

/-- **`𝖤(X)` at the background.** -/
def E (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : ℂ := polyE 𝒢.S n (X.H 𝒱) W

/-- **The Gaussian measure `μ_{C^{(n)}(Λ)}`** in the coordinates of `𝖻^*(Λ)`, and the field with given coordinates. -/
def μ : Measure (EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) := bgM hG 𝒢.ΩD X.qBg X.σ 𝒢.bs

/-- The field on `𝖻^*(Λ)` with the coordinates `x`. -/
def field (x : EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) : 𝒢.Fld :=
  fldR hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (WithLp.ofLp x)

/-- **The fluctuation integral** `∫χ^{(n)}(A)exp(Σ_Y𝐕(Y; A))dμ_{C^{(n)}(Λ)}(A)`. -/
def integral : ℂ := ∫ x, ((∏ b ∈ Finset.univ.filter (· ∈ 𝒢.bs), X.cut.χ b (𝒞.g * ‖X.field x b.1 b.2‖) : ℝ) : ℂ) *
  Complex.exp (∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (X.field x)) ∂X.μ

/-- The sum over the domains which meet `Λ` is a sum over sets of cubes. -/
lemma finsum_yMeets (f : Set 𝒢.Tr → ℂ) : ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), f Y =
    ∑ Y ∈ Finset.univ.filter (Meets X.ΛF), f (gset 𝒢.S n Y) := by
  have hn := 𝒢.step.lt_k.le
  have e : {Y | 𝒢.YMeets Y} = gset 𝒢.S n '' ↑(Finset.univ.filter (Meets X.ΛF)) := by
    ext Y
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : gset 𝒢.S n (scaleCubesIn 𝒢.S hn Y) = Y := gset_cubesIn hn h1.isCubeUnion
      refine ⟨scaleCubesIn 𝒢.S hn Y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        conn_cubesIn hn h1 (h2.mono Set.inter_subset_left), ?_⟩), h3⟩
      rw [h3, X.gset_ΛF]
      exact h2
    · rintro ⟨Y', hY', rfl⟩
      exact yMeets_gset hn X.gset_ΛF (Finset.mem_filter.1 (Finset.mem_coe.1 hY')).2
  have h1 : ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), f Y = ∑ᶠ (Y : Set 𝒢.Tr) (_ : Y ∈ {Y | 𝒢.YMeets Y}), f Y := rfl
  rw [h1, e, finsum_mem_image fun Y _ Y' _ h => by
    rw [← cubesIn_gset hn Y, ← cubesIn_gset hn Y', h]]
  exact finsum_mem_coe_finset _ _

lemma field_lie (x μ y) : X.field x μ y ∈ G.lie := fldR_lie _ _ _

lemma field_off (x) {μ y} (h : (μ, y) ∉ 𝒢.bs) : X.field x μ y = 0 := by
  by_cases h1 : ∃ c : LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC), key 𝒢.S n (μ, y) = c.1
  · obtain ⟨c, hc⟩ := h1
    refine (fldR_of_eq _ (b := (μ, y)) hc).trans (cvec_of_notMem hG _ fun h2 => h ?_)
    obtain ⟨b, hb, hb'⟩ := h2
    exact key_injective 𝒢.step.lt_k.le (hb'.trans hc.symm) ▸ hb
  · exact fldR_of_ne _ (b := (μ, y)) fun c hc => h1 ⟨c, hc⟩

omit X in
/-- A real function on `𝖻^*(Λ)` with `g‖A(b)‖ < ε^f` at every bond is a real field of the step. -/
lemma real_of_lt {g εf : ℝ} (hg : 0 < g) (hε : 0 < εf) {B : 𝒢.Fld} (h1 : ∀ μ y, B μ y ∈ G.lie)
    (h0 : ∀ μ y, (μ, y) ∉ 𝒢.bs → B μ y = 0) (h2 : ∀ μ y, ‖B μ y‖ < εf / g) : 𝒢.IsRealField g εf B := by
  have ht := div_pos hε hg
  have h3 : ‖B‖ < εf / g := (pi_norm_lt_iff ht).2 fun μ => (pi_norm_lt_iff ht).2 fun y => h2 μ y
  rw [lt_div_iff₀ hg, mul_comm] at h3
  exact ⟨⟨h0, fun μ y => G.lie_subset_lieC (h1 μ y), h3⟩, h1⟩

lemma field_real (x) (hx : ∀ b ∈ 𝒢.bs, 𝒞.g * ‖X.field x b.1 b.2‖ < 𝔫.εf) : 𝒢.IsRealField 𝒞.g 𝔫.εf (X.field x) := by
  refine real_of_lt 𝒞.g_pos X.εf_pos (X.field_lie x) (fun μ y h => X.field_off x h) fun μ y => ?_
  by_cases h : (μ, y) ∈ 𝒢.bs
  · have h1 := hx (μ, y) h
    rw [lt_div_iff₀ 𝒞.g_pos, mul_comm]
    exact h1
  · refine lt_of_eq_of_lt (congrArg norm (X.field_off x h)) ?_
    rw [norm_zero]
    exact div_pos X.εf_pos 𝒞.g_pos

omit X in
lemma cut_real {g εf : ℝ} {B : 𝒢.Fld} (hB : 𝒢.IsRealField g εf B) (hg : 0 < g) (hε : 0 < εf) (Y : Finset (scaleGrid 𝒢.S n).Idx) :
    𝒢.IsRealField g εf (WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) B) := by
  have h3 := hB.1.small
  refine real_of_lt hg hε (fun μ y => ?_) (fun μ y h => ite_eq_right fun h' => h h'.1) fun μ y => ?_
  · unfold WalkFamilies.cut; split_ifs
    · exact hB.2 μ y
    · exact G.zero_mem_lie
  · unfold WalkFamilies.cut; split_ifs
    · rw [lt_div_iff₀ hg, mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (B μ) y).trans (norm_le_pi_norm B μ)) hg.le) h3
    · rw [norm_zero]; exact div_pos hε hg

/-- The integral of the theorem is the one of the data. -/
theorem integral_eq : X.integral 𝒱 = X.A.bgInt (X.dBg 𝒱).vac ∅ X.qBg X.σ 0 := by
  unfold integral ActStep.bgInt
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show _ * _ = _ • (Complex.exp _ • ∏ g ∈ (∅ : Finset PEmpty), _)
  rw [Finset.prod_empty, smul_eq_mul, smul_eq_mul, mul_one]
  by_cases hx : ∀ b ∈ 𝒢.bs, 𝒞.g * ‖X.field x b.1 b.2‖ < 𝔫.εf
  · have hA := X.field_real x hx
    refine congrArg (_ * Complex.exp ·) ?_
    rw [X.finsum_yMeets]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hB := cut_real hA 𝒞.g_pos X.εf_pos Y
    refine ((((𝒱.clauses 𝒢).1 𝒞 X.bgArgs).2.2 _ (yMeets_gset 𝒢.step.lt_k.le X.gset_ΛF (Finset.mem_filter.1 hY).2) _ hA).2 _ hB ?_).1
    intro μ y h1 h2
    by_cases h : (μ, y) ∈ 𝒢.bs
    · exact (ite_eq_left ⟨h, h1, h2⟩).symm
    · rw [X.field_off x h]
      exact (ite_eq_right fun h' => h h'.1).symm
  · push Not at hx
    obtain ⟨b, hb, hb'⟩ := hx
    have h0 : ∏ b ∈ Finset.univ.filter (· ∈ 𝒢.bs), X.cut.χ b (𝒞.g * ‖X.field x b.1 b.2‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (X.cut.zero b _ hb')
    have h1 : ∀ z w : ℂ, ((∏ b ∈ Finset.univ.filter (· ∈ 𝒢.bs), X.cut.χ b (𝒞.g * ‖X.field x b.1 b.2‖) : ℝ) : ℂ) * z =
        ((∏ b ∈ Finset.univ.filter (· ∈ 𝒢.bs), X.cut.χ b (𝒞.g * ‖X.field x b.1 b.2‖) : ℝ) : ℂ) * w := fun z w => by
      rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
    exact h1 _ _

/-- The conditions of `lem:activity-term` and `lem:activity-sum` hold. -/
lemma cond : ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (𝔫.εf / 𝒞.g) ∧
    0 ≤ epsH0 𝔫.cA E₀ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (𝔫.εf / 𝒞.g) ∧
    2 ^ 11 * epsH0 𝔫.cA E₀ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (𝔫.εf / 𝒞.g) ≤
      X.C₁₁ * 𝔫.εf ∧ X.C₁₁ * 𝔫.εf ≤ 1 :=
  step_threshold X.act.1 X.L49 X.hκ X.hE X.C₁₀_pos X.εf_pos 𝒞.g_pos X.block X.thr₁ X.thr₂

include X in
lemma bs_sub : 𝒢.bs ⊆ bStarO 𝒢.S n := by rw [X.bs_eq]; exact fun _ h => h.1

lemma hSΛ : ∀ b ∈ 𝒢.bs, levelPoint 𝒢.S n b.2 ∈ gset 𝒢.S (n + 1) X.ΛF := fun b hb => by
  rw [X.gset_ΛF]; rw [X.bs_eq] at hb; exact hb.2.1

/-- **(iii) at the background**: `|𝖧(Z)| ≤ C₁₁ε^fe^{-(1 + δ_L)κd_{n+1}(Z)}`, and `𝖧(Z) = 0` if `Z` does not meet `Λ`. -/
theorem background_iii {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : (scaleGrid 𝒢.S (n + 1)).Conn Z) :
    ‖X.H 𝒱 Z‖ ≤ X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  obtain ⟨hcond, h0, h1, h2⟩ := X.cond
  have hκ0 : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
  have hs : 2 ^ 9 * epsH0 𝔫.cA E₀ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM)
      (𝔫.εf / 𝒞.g) ≤ 1 := by linarith only [h0, h1, h2]
  have h := (actH_le X.A (X.dBg 𝒱) X.act hcond 𝒢.D.U_G X.bs_sub isOpen_univ hZ
    (w := fun _ => bgW hG (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U) analyticOnNhd_const
    (fun _ _ => X.adm Z 𝔫.CA) hs).2 0 (Set.mem_univ _)
  refine h.trans (mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (h0.trans (by linarith only [h0, h1])))
  have hd : 0 ≤ (scaleGrid 𝒢.S (n + 1)).d Z ∅ := Contracted.Grid.d_nonneg _ _
  have h3 : 0 ≤ κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅ := mul_nonneg hκ0 hd
  linarith only [h3]

lemma H_zero {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : ¬ MeetsC X.ΛF Z) : X.H 𝒱 Z = 0 :=
  actH_zero_meet X.A (X.dBg 𝒱) X.hSΛ hZ _ _

/-- **(i)**: the integral is the sum over the sets of pairwise compatible polymers of `π_{n+1}` which meet `Λ`. -/
theorem background_i : X.integral 𝒱 =
    Cluster.Xi (PolymerGrid.incP (polyΛ X.ΛF)) Finset.univ (fun Z => X.H 𝒱 Z.1) := by
  rw [X.integral_eq 𝒱]
  refine (polymer_sum X.A (X.dBg 𝒱) X.act X.cond.1 𝒢.D.U_G X.bs_sub isOpen_univ
    (w := fun _ => bgW hG (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U) analyticOnNhd_const
    (fun _ _ => X.adm Finset.univ 𝔫.CA) (Set.mem_univ 0) X.hSΛ X.bg).trans ?_
  exact Xim_empty _ _

/-- **The last statement** at the background: the logarithm of the integral is `Σ_X𝖤(X)`, and
`|𝖤(X)| ≤ C₇C₁₁ε^fe^{-κd_{n+1}(X)}`. -/
theorem background_log : X.integral 𝒱 ≠ 0 ∧
    (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L u) =
        Cluster.Xi (PolymerGrid.incP (polyΛ X.ΛF)) Finset.univ (fun Z => (u : ℂ) * X.H 𝒱 Z.1)) ∧
      Complex.exp (L 1) = X.integral 𝒱 ∧
      L 1 = ∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W, X.E 𝒱 W) ∧
    ∀ W, ‖X.E 𝒱 W‖ ≤ PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d W ∅)) := by
  obtain ⟨-, h0, h1, h2⟩ := X.cond
  have hk := (kappa_le X.hκ).2
  have hk0 : 0 ≤ PolymerGrid.kappa2 := by unfold PolymerGrid.kappa2; positivity
  have hε : 0 ≤ X.C₁₁ * 𝔫.εf := (mul_nonneg (by norm_num) h0).trans h1
  obtain ⟨g1, ⟨L, g2, g3, g4, g5⟩, g6⟩ := polyΛ_log 𝒢.S n X.ΛF (X.H 𝒱) (fun Z hZ => X.H_zero 𝒱 hZ) (κr := 11 / 10 * κ)
    (by linarith only [hk, hk0]) hε X.thr₁ (fun Z hZ => X.background_iii 𝒱 hZ)
  rw [← X.background_i 𝒱] at g1
  refine ⟨g1, ⟨L, g2, g3, g4, ?_, g5⟩, fun W => (g6 W).trans ?_⟩
  · rw [g4 1 (right_mem_Icc.2 zero_le_one), X.background_i 𝒱]
    simp only [Complex.ofReal_one, one_mul]
  · have hC : 0 ≤ PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) := mul_nonneg (div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le) hε
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (Contracted.Grid.d_nonneg _ _)

end FluctStep

end WalkFamilies
end CoreLean
