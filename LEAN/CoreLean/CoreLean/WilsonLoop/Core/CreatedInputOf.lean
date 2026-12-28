module

public import CoreLean.WilsonLoop.Core.StepSource
public import CoreLean.WilsonLoop.Core.OpenDomains
public import CoreLean.WilsonLoop.Core.CreatedChartOf
public import CoreLean.WilsonLoop.Core.StepRestParts

@[expose] public section

/-!
# The input of the new `𝐑`-terms from the terms of the density

`prop:step-r-family` and `thm:step-density`(iii) (Core, `BALABAN_CORE.tex`): the new terms are formed from the `𝐑`-terms of the density which are not
collected. Their hypotheses are of three kinds: the properties of the old terms, which are those of `def:other-terms`(i) with open domains; the
properties of the source of the step; and inequalities between numbers.

* `OldRTerms`: the `𝐑`-terms which a step meets.
* `FluctStep.CreatedNums`: the inequalities between the numbers.
* `FluctStep.createdInput`, `FluctStep.createdInput_isReady`: the input of the new terms.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (FinerIdx MoveNums RTermFamily RealInvariant QWeights TrivTerm CubeGrid createdConst kappaC)

variable {N : ℕ} [NeZero N]

/-- **The `𝐑`-terms which a step meets**: a finite set of pairs `(j, X)`, `1 ≤ j ≤ n`, `X` connected, and for each scale `j` a family, with
the properties of `def:other-terms`(i), with open domains, and with the expansion near the trivial pair; `side` is a common multiple of the sides of the grids `𝗋_j`. -/
structure OldRTerms {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (β κ Λ : ℝ) (ϱ : Fin (n + 1) → ℝ) where
  T : Finset (FinerIdx hn)
  R : ∀ j : Fin (n + 1), RTermFamily N (FinerIdx.grid hn j)
  side : ℕ
  mem : ∀ i ∈ T, i.2 ∈ WilsonLoop.Cubes.domains (FinerIdx.grid hn i.1).num ∧ 1 ≤ (i.1 : ℕ)
  bounded : ∀ i ∈ T, ∃ 𝔘 r, (R i.1).IsBounded G 𝔘 r (ϱ i.1) κ ∧ r.side ∣ side
  isOpen : ∀ i ∈ T, (R i.1).HasOpenDomains G
  triv : ∀ i ∈ T, (i.1 : ℕ) < n → ∃ w : QWeights, w.Le N Λ ∧
    TrivTerm hG i.dom i.1 β w ((R i.1).pairSet i.2) ((R i.1).onPairs i.2) (ϱ i.1 * Real.exp (-κ * i.size))

namespace OldRTerms

variable {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {hn : n ≤ S.k} {β κ Λ : ℝ} {ϱ : Fin (n + 1) → ℝ} (P : OldRTerms hG S hn β κ Λ ϱ)

theorem isOldTerm {i : FinerIdx hn} (hi : i ∈ P.T) :
    WilsonLoop.IsOldTerm G i.dom ((P.R i.1).pairSet i.2) ((P.R i.1).onPairs i.2) (ϱ i.1 * Real.exp (-(κ * i.size))) := by
  obtain ⟨𝔘, r, h, -⟩ := P.bounded i hi
  rw [← neg_mul]
  exact h.isOldTerm (P.isOpen i hi) (P.mem i hi).1 h.sites_subset

theorem realInvariant {i : FinerIdx hn} (hi : i ∈ P.T) : RealInvariant G i.dom ((P.R i.1).pairSet i.2) ((P.R i.1).onPairs i.2) := by
  obtain ⟨𝔘, r, h, -⟩ := P.bounded i hi
  exact fun q hq q' _ hr u hu h1 h2 => h.onPairs_gauge (P.mem i hi).1 h.sites_subset hq hr hu h1 h2

end OldRTerms

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

/-- **The numbers of the new terms** (`eq:step-r-constant`, `lem:step-radii`, `lem:step-r-constants`) for the set `T` of the terms: the numbers `m` of the
moves, the radius `α` of the pairs, the largest radii `b₀`, `b₁` of the representatives, the number `B_𝔟` of the source, the number `η`, the constant of the cut-offs of the cubes, the threshold `t`, the constants of
the potentials, and the rate `κ_r`. -/
structure CreatedNums (F : WalkNums) (κp c₁₂ C₁₉ : ℝ) (T : Finset (FinerIdx 𝒢.step.lt_k.le)) (m : MoveNums) (Bb t : ℝ) (ϱ : Fin (n + 1) → ℝ) where
  α : ℝ
  b₀ : ℝ
  b₁ : ℝ
  η : ℝ
  cζ : ℝ
  εW : ℝ
  εV' : ℝ
  κr : ℝ
  t_pos : 0 < t
  t_eq : 5 / 3 * t = 𝔫.εf / 𝒞.g
  cut : ∀ b, ∀ s, 0 ≤ s → X.cut.χ b (𝒞.g * s) = if s < t then 1 else 0
  cond : ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ εV' (4 / 3 * t)
  shift_le : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ 1 / 2 * εV'
  shift_const : (E₀ + 32 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) * t ^ 2) * (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) ≤ E₀ * (1 / 2 * εV')
  κr_ge : PolymerGrid.kappa2 ≤ κr
  κr_le : κr ≤ 5 / 4 * κ
  small : 2 ^ 11 * epsHm 𝔫.cA E₀ εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t 0 ≤ PolymerGrid.c7 * Real.exp (-3 * κr)
  κ_ge : 5 * (kappaC + 6) ≤ κ
  κp_ge : 2 ^ 10 * κ ≤ κp
  η_le : 2 * η ≤ m.ts
  εW_pos : 0 < εW
  εW_le : εW ≤ 1 / 2 * εV'
  εW_ge : createdConst 𝒢.S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) ≤ E₀ * εW
  βd_eq : 𝒢.Q.βd = F.β
  Lω : (𝒢.S.L : ℝ) ^ 4 * WilsonLoop.layerOmega 𝒢.S 𝔫.mw F ≤ 1 / 2
  α_nonneg : 0 ≤ α
  α_le : 6 * (𝒢.S.L : ℝ) ^ 3 * α ≤ 1
  good : m.GoodPair
  ϱ_nonneg : ∀ j, 0 ≤ ϱ j
  η_pos : 0 < η
  η₀_le : 2 * (𝒢.S.L : ℝ) ^ 3 * WilsonLoop.FieldNums.η₀ X.hmw X.hC F κp C₁₉ Bb ≤ η
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) W, ZetaBounds 𝒢.S W n cζ (StepCubes.stepZeta 𝒢.S n k)
  rows_small : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂

variable {X} {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {m : MoveNums} {Bb cΓ t : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- The number of the created terms is monotone in the sum of the bounds. -/
theorem createdConst_mono {S : SeqDom} {m : MoveNums} {η cζ a b : ℝ} (hη : 0 ≤ η) (hts : 0 ≤ m.ts) (hc : 0 ≤ cζ)
    (hf : 0 ≤ 1 + WilsonLoop.finerConst m.Λ (WilsonLoop.finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) (h : a ≤ b) : createdConst S m η cζ a ≤ createdConst S m η cζ b := by
  have hD : 0 ≤ PolymerGrid.D7 := PolymerGrid.D7_pos.le
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (by positivity) hf) (div_nonneg hη hts))

/-- **The input of the new terms.** -/
def createdInput (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ m.Λ ϱ) (hs : X.StepSource O t Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T m Bb t ϱ) :
    X.CreatedInput O where
  T := P.T
  f i := (P.R i.1).onPairs i.2
  𝔇 i := (P.R i.1).pairSet i.2
  m := m
  α := ν'.α
  b₀ := ν'.b₀
  b₁ := ν'.b₁
  Bb := Bb
  η := ν'.η
  cζ := ν'.cζ
  ϱ := ϱ
  t := t
  εW := ν'.εW
  εV' := ν'.εV'
  κr := ν'.κr
  reads i hi := ⟨WilsonLoop.Cubes.mem_domains.1 (P.mem i hi).1, (P.isOldTerm hi).reads⟩
  inv i hi := P.realInvariant hi
  t_pos := ν'.t_pos
  t_eq := ν'.t_eq
  cut := ν'.cut
  cond := ν'.cond
  shift_le := ν'.shift_le
  shift_const := ν'.shift_const
  κr_ge := ν'.κr_ge
  κr_le := ν'.κr_le
  small := ν'.small
  κ_ge := ν'.κ_ge
  κp_ge := ν'.κp_ge
  η_le := ν'.η_le
  εW_pos := ν'.εW_pos
  εW_le := ν'.εW_le
  εW_ge Z := (createdConst_mono ν'.η_pos.le (by linarith only [ν'.η_pos, ν'.η_le]) ν'.cζ_nonneg
    (add_nonneg zero_le_one WilsonLoop.finerConst_nonneg)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _)) fun j _ _ => ν'.ϱ_nonneg j)).trans ν'.εW_ge
  nums := hs.nums
  cΓ := cΓ
  cΓ_le := hs.cΓ_le
  adm := hs.adm
  rows := hs.rows

/-- **The conditions of the new terms which do not depend on the pair hold.** -/
theorem createdInput_isReady (hsimple : G.IsSimple) (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ m.Λ ϱ) (hs : X.StepSource O t Bb cΓ)
    (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T m Bb t ϱ) : (createdInput P hs ν').IsReady where
  simple := hsimple
  L11 := le_trans (by norm_num) X.L49
  βd_eq := ν'.βd_eq
  β_nonneg := F.β_pos.le
  β_le := F.β_lt.le
  Lω := WilsonLoop.cube_layerOmega_le ν'.Lω
  α_nonneg := ν'.α_nonneg
  α_le := ν'.α_le
  good := ν'.good
  ϱ_nonneg := ν'.ϱ_nonneg
  η_pos := ν'.η_pos
  η₀_le := ν'.η₀_le
  cζ_nonneg := ν'.cζ_nonneg
  zeta := ν'.zeta
  one_le i hi := (P.mem i hi).2
  layer _ _ _ x _ := GridMaps.walkSeq_sc_le 𝒢.S 𝔫.mw X.hmw X.hC x
  old i hi := P.isOldTerm hi
  triv i hi hlt := by
    obtain ⟨w, h1, h2⟩ := P.triv i hi hlt
    refine ⟨w, h1, ?_⟩
    rw [← neg_mul]
    exact h2
  rows_small := ν'.rows_small
  rows_holo := hs.rows_holo

end FluctStep

end WalkFamilies
end CoreLean

end
