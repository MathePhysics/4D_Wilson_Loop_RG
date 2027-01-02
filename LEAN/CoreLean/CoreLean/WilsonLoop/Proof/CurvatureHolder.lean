module

public import CoreLean.WilsonLoop.Core.PairSpaceGauge
import CoreLean.ShortestExists
import CoreLean.WilsonLoop.Core.BondDisplacement
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.CubeFlatDifferences
import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.WilsonLoop.Core.HodgeHolderInterior
import CoreLean.WilsonLoop.Core.SiteBoxOscillation
import CoreLean.WilsonLoop.Core.TwoLatticeCurrent
import CoreLean.WilsonLoop.Lattice.GaugeTransformMem
import CoreLean.WilsonLoop.Proof.LinearBianchi

/-!
# Hölder control of the curvature from a divergence form of the current

## Main statements

* `exists_holder_curv_of_current_on` gives the supremum and transported Hölder bounds
  when a cube around each first site lies in the domain.
* `exists_holder_curv_of_current` specialises this estimate to a single pair of nested cubes.

## Implementation notes

In units of `s` lattice steps the mesh is `s⁻¹`. On the covering lattice we use the interior
Hodge estimate at scale `k = ⌊s/40⌋`. The coordinate gauge controls both transport errors
and the flat exterior difference. Only the off-diagonal part of the tensor enters the current.

## References

Supplement `eq:cut-holder`, Core `def:current`, `lem:current-plaquettes`,
`def:local-divergence-form`, `lem:glued-admissible`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports RegularAverages TensorDivergence
open InteriorSchauder (InQ)

local notation "Λ" => (Fin 4 → ℤ)

/-- Change of mesh in the flat estimate of `eq:cut-holder`. The residuals at mesh `s⁻¹`
decrease at mesh `k⁻¹`. Only the output Hölder quotient loses the ratio of the scales. -/
private theorem exists_flat_holder {D : ℝ} (hD : 0 < D) (hD' : D < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {s k : ℕ}, 1 ≤ k → k ≤ s → s ≤ 80 * k →
      ∀ (w K : Fin 4 → Fin 4 → Λ → V) (ψ : Λ → V) {E : ℝ}, 0 ≤ E →
      (∀ μ z, w μ μ z = 0) →
      (∀ z, InQ 0 (8 * k) z → ∀ μ ν, ‖w μ ν z‖ ≤ E ∧ ‖K μ ν z‖ ≤ E ∧ ‖ψ z‖ ≤ E) →
      (∀ μ ν z m, InQ 0 (8 * k) z → InQ 0 (8 * k) (z + m) →
        ‖K μ ν (z + m) - K μ ν z‖ ≤ E * (l1 m / s) ^ D) →
      (∀ z, InQ 0 (8 * k) z → ∀ ν,
        ‖freeDs2 (s : ℝ)⁻¹ w ν z - freeDs2 (s : ℝ)⁻¹ K ν z - dfw (s : ℝ)⁻¹ ν ψ z‖ ≤ E) →
      (∀ z, InQ 0 (8 * k) z → ∀ ρ μ ν, ‖dfw (s : ℝ)⁻¹ ρ (w μ ν) z -
        dfw (s : ℝ)⁻¹ μ (w ρ ν) z + dfw (s : ℝ)⁻¹ ν (w ρ μ) z‖ ≤ E) →
      ∀ μ ν m, InQ 0 (4 * k) m → ‖w μ ν m - w μ ν 0‖ ≤ C * E * (l1 m / s) ^ D := by
  obtain ⟨C, hC, H⟩ := exists_norm_sub_le_of_hodge_interior hD hD'
  refine ⟨C * 80 ^ D, by positivity, ?_⟩
  intro V _ _ _ s k hk hks hsk w K ψ E hE hw hB hH hp hq μ ν m hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < (s : ℝ) := hk'.trans_le (by exact_mod_cast hks)
  let b := (k : ℝ)⁻¹
  let A (i j : Fin 4) := if i ≠ j then K i j else 0
  let p i z := freeDs2 b w i z - freeDs2 b K i z - dfw b i ψ z
  let q i j l z := dfw b i (w j l) z - dfw b j (w i l) z + dfw b l (w i j) z
  have scale (v : V) : ‖(k : ℝ) • v‖ ≤ ‖(s : ℝ) • v‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hk'.le, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hks) (norm_nonneg _)
  have hdata (z) (hz : InQ 0 (8 * k) z) : (∀ i j,
      ‖w i j z‖ ≤ E ∧ ‖A i j z‖ ≤ E ∧ ‖p j z‖ ≤ E ∧ ∀ l, ‖q l i j z‖ ≤ E) ∧ ‖ψ z‖ ≤ E := by
    refine ⟨fun i j ↦ ⟨(hB z hz i j).1, ?_, ?_, fun l ↦ ?_⟩, (hB z hz 0 0).2.2⟩
    · by_cases h : i ≠ j
      · simpa only [A, ite_eq_left h] using (hB z hz i j).2.1
      · simpa only [A, ite_eq_right h, Pi.zero_apply, norm_zero] using hE
    · refine le_trans ?_ (hp z hz j)
      simp only [p, b, freeDs2_eq_sum_erase, dbw, dfw, inv_inv, ← Finset.smul_sum, ← smul_sub]
      exact scale _
    · refine le_trans ?_ (hq z hz l i j)
      simp only [q, b, dfw, inv_inv, ← smul_sub, ← smul_add]
      exact scale _
  have hmod (i j z t) (hz : InQ 0 (8 * k) z) (ht : InQ 0 (8 * k) (z + t)) :
      ‖A i j (z + t) - A i j z‖ ≤ E * (b * l1 t) ^ D := by
    have ht₀ := l1_nonneg t
    unfold A
    split
    · refine (hH i j z t hz ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) ?_ hD.le) hE)
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left ht₀ hk' (by exact_mod_cast hks)
    · rw [Pi.zero_apply, Pi.zero_apply, sub_self, norm_zero]
      unfold b
      positivity
  have hdiv (z : Λ) (_ : InQ 0 (5 * k) z) (j) :
      ∑ i, dbw b i (w i j) z = ∑ i, dbw b i (A i j) z + dfw b j ψ z + p j z := by
    have hw' : ∑ i, dbw b i (w i j) z = freeDs2 b w j z := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i = j <;> simp [h, dbw, hw]
    have ha : ∑ i, dbw b i (A i j) z = freeDs2 b K j z := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i = j <;> simp [A, h, dbw]
    rw [hw', ha]
    unfold p
    abel
  have he := H hk 0 hdata hmod hdiv (fun _ _ _ _ _ ↦ rfl) μ ν 0 m
    (by intro i; simp) (by rwa [zero_add])
  rw [zero_add] at he
  have ht := l1_nonneg m
  have hr : (k : ℝ)⁻¹ * l1 m ≤ 80 * (l1 m / s) := by
    rw [mul_comm, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ hk' hs]
    calc _ ≤ l1 m * (80 * k) := by gcongr; exact_mod_cast hsk
      _ = _ := by ring
  refine he.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hr hD.le) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 80) (by positivity)]
  ring

variable {N n s k : ℕ} [NeZero n] {G : GaugeGroup N} {U : Config N n}
  {X : Finset (Site n)} {x : Site n} {η D : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The covering distance of the shortest displacement in `eq:cut-holder`. -/
private theorem l1_displacement (x y : Site n) : l1 (displacement x y) = d1 x y := by
  simp only [l1, d1, ← natAbs_displacement, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

/-- The supremum estimate of Core `lem:current-plaquettes` in the chosen units. -/
private theorem norm_curv_le_of_plaq [NeZero N] (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) {b : ℝ} (hb : 0 < b) {μ ν : Fin 4}
    (hp : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ η * b ^ 2) :
    ‖curv (b : ℂ) hG U μ ν x‖ ≤ Real.sqrt N * η := by
  have hmem := plaq_mem_carrier_of_bonds (hU μ x) (hU ν _) (hU μ _) (hU ν x)
  simpa only [one_pow, one_mul] using sq_mul_norm_curv_le hG hb zero_lt_one hmem
    (δ := η) (by rw [div_one]; exact (hs_le_opNorm (NeZero.pos N) _).trans hp)

/-- The two flat errors on the cover, from `lem:current-plaquettes` and the linear Bianchi
estimate in `eq:cut-holder`. Only the central equation and the neighbouring values enter. -/
private theorem flat_errors [NeZero N] (hG : G.LieInput) (hU : LatticeKappa.IsGField G U)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hη : 0 ≤ η) (K : Form2 N n) (ψ : Form0 N n)
    (p : Form1 N n) (z : Λ)
    (hP : ∀ μ ν y, dinf y (ofs x z) ≤ 1 → ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤ η * b ^ 2)
    (hL : ∀ μ y, dinf y (ofs x z) ≤ 1 → ‖(U μ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * b)
    (hB : ∀ μ y, dinf y (ofs x z) ≤ 1 →
      (∀ ν, ‖K ν μ y‖ ≤ η) ∧ ‖ψ y‖ ≤ η ∧ ‖p μ y‖ ≤ η)
    (hJ : ∀ μ, current b hG U μ (ofs x z) =
      Ds2 b U K μ (ofs x z) + D0 b U ψ μ (ofs x z) + p μ (ofs x z))
    (w : Fin 4 → Fin 4 → Λ → Mat) (hw : ∀ μ ν t, w μ ν t = curv b hG U μ ν (ofs x t)) :
    (∀ ν, ‖freeDs2 b w ν z - freeDs2 b (fun i j t ↦ K i j (ofs x t)) ν z -
      dfw b ν (fun t ↦ ψ (ofs x t)) z‖ ≤ η + 2 * η * (3 * (Real.sqrt N * η) + 3 * η + η)) ∧
    ∀ ρ μ ν, ‖dfw b ρ (w μ ν) z - dfw b μ (w ρ ν) z + dfw b ν (w ρ μ) z‖ ≤
      26 * Real.sqrt N * η ^ 2 := by
  have h₀ : dinf (ofs x z) (ofs x z) ≤ 1 := by simp
  constructor
  · intro ν
    refine le_trans (norm_flat_residual_le (U := fun i t ↦ U i (ofs x t))
      (w := w) (k := fun i j t ↦ K i j (ofs x t)) (ψ := fun t ↦ ψ (ofs x t))
      (p := p ν (ofs x z)) (x := z) (μ := ν) (M := Real.sqrt N * η) (A := η) (B := η)
      hb hη ⟨hU.gauge ν _, hL ν _ h₀⟩ ?_ ?_ ?_ ?_ ?_)
      (add_le_add_left (hB ν _ h₀).2.2 _)
    · intro i _
      rw [ofs_sub_single_one]
      exact ⟨hU.gauge i _, hL i _ (dinf_sub_unit _ _)⟩
    · intro i _
      rw [hw, ofs_sub_single_one]
      exact norm_curv_le_of_plaq hG hU hb (hP i ν _ (dinf_sub_unit _ _))
    · intro i _
      rw [ofs_sub_single_one]
      exact (hB ν _ (dinf_sub_unit _ _)).1 i
    · rw [ofs1]
      exact (hB ν _ (dinf_add_unit _ _)).2.1
    · have he := hJ ν
      rw [current, Ds2_ofs, Ds2_ofs, D0_ofs] at he
      rw [show w = fun i j t ↦ curv b hG U i j (ofs x t) from
        funext fun i ↦ funext fun j ↦ funext (hw i j)]
      exact he
  · intro ρ μ ν
    let V : GField G n := fun i y ↦ ⟨U i y, hU i y⟩
    simp only [dfw, hw, e4, ofs1, ← smul_sub, ← smul_add]
    refine GField.norm_curv_exteriorDiff_le hG V ρ μ ν (ofs x z) hb hb' (K := η) ?_ ?_
    · simp only [TorusSite.bianchiFaces, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, TorusSite.unit_const]
      exact ⟨hP ρ ν _ h₀, hP μ ν _ h₀, hP μ ν _ (dinf_add_unit _ _),
        hP ρ ν _ (dinf_add_unit _ _), hP ρ μ _ (dinf_add_unit _ _)⟩
    · simp only [TorusSite.bianchiBonds, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, TorusSite.unit_const]
      exact ⟨hL ν _ h₀, hL ρ _ (dinf_add_unit _ _), hL ν _ (dinf_add_unit _ _),
        hL μ _ (dinf_add_unit _ _), hL ν _ (dinf_add_unit _ _)⟩

/-- Transport on the cube in `eq:cut-holder` costs one extra power of the field size. -/
private theorem transport_error (hU : U.IsGaugeField) (hs : 0 < s)
    (hn : 4 * s < n) (hks : 40 * k ≤ s) (hη : 0 ≤ η) (hD : D ≤ 1)
    (hL : ∀ μ y, dinf y x ≤ 4 * k + 1 → ‖(U μ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * (s : ℝ)⁻¹)
    {y y' : Site n} (hy : dinf y x ≤ 4 * k) (hy' : dinf y' x ≤ 4 * k)
    {γ : List (Bond n)} (hγ : IsShortest y y' γ) (Z Y : Mat) :
    |‖Ad (U.hol γ) Z - Y‖ - ‖Z - Y‖| ≤ 2 * η * ‖Z‖ * ((d1 y y' : ℝ) / s) ^ D := by
  have hdist : dinf y y' ≤ 8 * k := by
    have := dinf_triangle y x y'
    rw [dinf_comm x y'] at this
    omega
  have hd : d1 y y' ≤ s := by have := d1_le_four_dinf y y'; omega
  have hpath := shortest_in_cube hγ hy hy' (by omega)
  rw [div_eq_inv_mul, ← hγ.2.2]
  refine abs_norm_Ad_hol_sub_sub_le (U := U) ?_ hη (by positivity) hD ?_ Z Y
  · intro b hb
    refine ⟨val_isU hU b, Config.norm_val_sub_one_le (S := fun y ↦ dinf y x ≤ 4 * k)
      (fun i y hy _ ↦ ?_) (hpath b hb)⟩
    have h := hL i y (by omega)
    exact ⟨h, (norm_inv_sub_one' (hU i y)).trans_le h⟩
  · rw [hγ.2.2, ← div_eq_inv_mul]
    exact (div_le_one (by positivity : (0 : ℝ) < s)).2 (by exact_mod_cast hd)

/-- The radius of the covering cube in the proof of `eq:cut-holder`. -/
private theorem dinf_ofs_le_of_inQ (x : Site n) {z : Λ} (hz : InQ 0 (8 * k) z) :
    dinf (ofs x z) x ≤ 4 * k := by
  apply mem_siteBox.mp
  apply ofs_mem_siteBox
  intro i
  have := hz i
  simp only [Pi.zero_apply, sub_zero] at this
  omega

/-- Ordinary differences of the pulled-back tensor in the coordinate gauge of
`eq:cut-holder`. The box condition of `def:local-divergence-form` is checked on both cells. -/
private theorem norm_sub_tensor_le (hU : U.IsGaugeField) (hs : 0 < s)
    (hn : 4 * s < n) (hk : 1 ≤ k) (hks : 40 * k ≤ s) (hη : 0 ≤ η) (hD : D ≤ 1)
    (hX : ∀ y, dinf y x ≤ s → y ∈ X)
    (hL : ∀ μ y, dinf y x ≤ 4 * k + 1 → ‖(U μ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * (s : ℝ)⁻¹)
    {K : Form2 N n} (hK : ∀ μ ν, ∀ y ∈ X, ‖K μ ν y‖ ≤ η)
    (hH : HolderBoundOn U X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ K i.1 i.2) η D)
    (μ ν : Fin 4) (z m : Λ) (hz : InQ 0 (8 * k) z) (hm : InQ 0 (8 * k) (z + m)) :
    ‖K μ ν (ofs x (z + m)) - K μ ν (ofs x z)‖ ≤ (η + 2 * η * η) * (l1 m / s) ^ D := by
  have hy := dinf_ofs_le_of_inQ x hz
  have hy' := dinf_ofs_le_of_inQ x hm
  set y := ofs x z
  set y' := ofs x (z + m)
  have hyX := hX y (by omega)
  have hy'X := hX y' (by omega)
  have hd : dinf y' y ≤ 8 * k := by
    have := dinf_triangle y' x y
    rw [dinf_comm x y] at this
    omega
  have hd' : d1 y y' ≤ s := by
    have := d1_le_four_dinf y y'
    rw [dinf_comm y' y] at hd
    omega
  have he : displacement y y' = m := by
    rw [show y' = ofs y m from (ofs_ofs x z m).symm]
    apply displacement_ofs
    intro i
    have h₁ := hz i
    have h₂ := hm i
    simp only [Pi.zero_apply, Pi.add_apply, sub_zero] at h₁ h₂
    have ha := abs_le.mp (show |z i| ≤ 4 * (k : ℤ) by omega)
    have hb := abs_le.mp (show |z i + m i| ≤ 4 * (k : ℤ) by omega)
    suffices |m i| ≤ 8 * (k : ℤ) by omega
    exact abs_le.mpr ⟨by omega, by omega⟩
  rw [← he, l1_displacement]
  by_cases h : y = y'
  · rw [h, sub_self, norm_zero]
    positivity
  obtain ⟨γ, hγ⟩ := Transports.exists_shortest y y'
  have ht := hH (μ, ν) y y' γ hyX hy'X hγ (Transports.d1_pos h) hd' (fun t ht ↦ by
    have hu := mem_siteBox.mp (ofs_mem_siteBox_of_mem_boxHull
      (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) ht)
    exact hX _ ((dinf_triangle _ y x).trans (by omega)))
  have herr := transport_error hU hs hn hks hη hD hL hy hy' hγ (K μ ν y') (K μ ν y)
  rw [add_mul]
  have he' := neg_le.mp (abs_le.mp herr).1
  rw [neg_sub] at he'
  refine (sub_le_iff_le_add'.mp he').trans (add_le_add ht ?_)
  gcongr
  exact hK μ ν y' hy'X

/-- The short pairs of `eq:cut-holder` when the links are already close to one. -/
private theorem exists_curv_near {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) {n s k : ℕ} [NeZero n],
      1 ≤ k → 40 * k ≤ s → s ≤ 80 * k → 4 * s < n →
      ∀ (U : Config N n), LatticeKappa.IsGField G U → ∀ (x : Site n) {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X : Finset (Site n)), (∀ y, dinf y x ≤ s → y ∈ X) →
      (∀ μ y, dinf y x ≤ 4 * k + 1 → ‖(U μ y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * (s : ℝ)⁻¹) →
      (∀ μ ν, ∀ y ∈ X, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * ((s : ℝ)⁻¹) ^ 2) →
      ∀ (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n),
      (∀ μ, ∀ y ∈ X, (∀ ν, ‖K ν μ y‖ ≤ η) ∧ ‖ψ y‖ ≤ η ∧ ‖p μ y‖ ≤ η) →
      HolderBoundOn U X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ K i.1 i.2) η D →
      (∀ μ, ∀ y ∈ X, current ((s : ℝ)⁻¹ : ℝ) hG U μ y =
        Ds2 ((s : ℝ)⁻¹ : ℝ) U K μ y + D0 ((s : ℝ)⁻¹ : ℝ) U ψ μ y + p μ y) →
      ∀ μ ν y γ, IsShortest x y γ → d1 x y ≤ 2 * k →
      ‖Ad (U.hol γ) (curv ((s : ℝ)⁻¹ : ℝ) hG U μ ν y) - curv ((s : ℝ)⁻¹ : ℝ) hG U μ ν x‖ ≤
        C * η * ((d1 x y : ℝ) / s) ^ D := by
  obtain ⟨C, hC, H⟩ := exists_flat_holder.{0} hD hD'
  let R := Real.sqrt N
  let A := 1 + R + (32 * R + 8) * |Θ|
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨(C + 1) * A, by positivity, ?_⟩
  intro G hG n s k _ hk hks hsk hn U hU x η hη hΘ X hX hL hP K ψ p hB hH hJ μ ν y γ hγ hd
  have hs : 0 < s := by omega
  let b := (s : ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  let w (i j : Fin 4) (t : Λ) := curv b hG U i j (ofs x t)
  have hF (i j) (u) (hu : u ∈ X) := norm_curv_le_of_plaq hG hU hb (hP i j u hu)
  have hsize : η ≤ A * η ∧ R * η ≤ A * η ∧ η + 2 * η * η ≤ A * η ∧
      η + 2 * η * (3 * (R * η) + 3 * η + η) ≤ A * η ∧
      26 * R * η ^ 2 ≤ A * η ∧ 2 * η * (R * η) ≤ A * η := by
    have h₁ := mul_le_mul_of_nonneg_right (hΘ.trans (le_abs_self Θ)) hη
    have h₂ := mul_le_mul_of_nonneg_left h₁ hR
    unfold A
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hη, h₁, h₂, mul_nonneg hR hη, sq_nonneg η, mul_nonneg hR (sq_nonneg η)]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hsize
  have hmem (z : Λ) (hz : InQ 0 (8 * k) z) := hX (ofs x z)
    ((dinf_ofs_le_of_inQ x hz).trans (by omega))
  have errors (z : Λ) (hz : InQ 0 (8 * k) z) := by
    have near (t) (ht : dinf t (ofs x z) ≤ 1) : dinf t x ≤ 4 * k + 1 :=
      (dinf_triangle _ (ofs x z) _).trans (by have := dinf_ofs_le_of_inQ x hz; omega)
    have mem (t) (ht : dinf t (ofs x z) ≤ 1) := hX t ((near t ht).trans (by omega))
    exact flat_errors hG hU hb hb' hη K ψ p z (x := x)
      (fun i j t ht ↦ hP i j t (mem t ht)) (fun i t ht ↦ hL i t (near t ht))
      (fun i t ht ↦ hB i t (mem t ht)) (fun i ↦ hJ i _ (hmem z hz)) w (fun _ _ _ ↦ rfl)
  have hm : InQ 0 (4 * k) (displacement x y) := by
    intro i
    rw [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs, natAbs_displacement]
    have := cd_le_d1 x y i
    omega
  have hw := H hk (by omega) hsk w (fun i j t ↦ K i j (ofs x t)) (fun t ↦ ψ (ofs x t))
    (mul_nonneg hA hη) (fun i t ↦ curv_self b hG U i _)
    (fun z hz i j ↦ ⟨(hF i j _ (hmem z hz)).trans h₂,
      ((hB j _ (hmem z hz)).1 i).trans h₁, ((hB j _ (hmem z hz)).2.1).trans h₁⟩)
    (fun i j z t hz ht ↦ (norm_sub_tensor_le hU.gauge hs hn hk hks hη hD'.le hX hL
      (fun i j u hu ↦ (hB j u hu).1 i) hH i j z t hz ht).trans
        (mul_le_mul_of_nonneg_right h₃
          (Real.rpow_nonneg (div_nonneg (l1_nonneg _) (by positivity)) _)))
    (fun z hz i ↦ ((errors z hz).1 i).trans h₄)
    (fun z hz i j l ↦ ((errors z hz).2 i j l).trans h₅) μ ν _ hm
  simp only [w, ofs_displacement, ofs_zero, l1_displacement] at hw
  have hy : dinf y x ≤ 4 * k := by rw [dinf_comm]; have := dinf_le_d1 x y; omega
  have ht := transport_error hU.gauge hs hn hks hη hD'.le hL (by simp) hy hγ
    (curv b hG U μ ν y) (curv b hG U μ ν x)
  have ht' := (mul_le_mul_of_nonneg_left (hF μ ν y (hX y (by omega)))
    (show 0 ≤ 2 * η by positivity)).trans h₆
  refine (sub_le_iff_le_add'.mp (abs_le.mp ht).2).trans
    ((add_le_add hw
      (mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg (by positivity) _))).trans_eq ?_)
  ring

/-- The gauge in the small-mesh case of `eq:cut-holder`. The two extra steps cover both
ends of every link used by the equations, including the far edges of the three-cells. -/
private theorem exists_gauge_near_of_plaq (hU : LatticeKappa.IsGField G U)
    (hk : 1 ≤ k) (hks : 40 * k ≤ s) (hn : 4 * s < n) (hη : 0 ≤ η)
    (hX : ∀ y, dinf y x ≤ s → y ∈ X)
    (hP : ∀ μ ν, ∀ y ∈ X, ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤ η * ((s : ℝ)⁻¹) ^ 2) :
    ∃ u : Site n → GLN, (∀ y, u y ∈ G.carrier) ∧ ∀ μ y, dinf y x ≤ 4 * k + 1 →
      ‖((U.gauge u μ y : GLN) : Mat) - 1‖ ≤ η * (s : ℝ)⁻¹ := by
  let h := 4 * k + 2
  have hs : 0 < s := by omega
  have hh : 6 * h ≤ s := by omega
  have hp : PlaqBound U (boxR x (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)))
      (η * ((s : ℝ)⁻¹) ^ 2) := by
    rw [boxR_eq_siteBox]
    exact fun i j y _ hy ↦ hP i j y (hX y ((mem_siteBox.mp hy.1).trans (by omega)))
  obtain ⟨u, hu, hL⟩ := exists_gauge_near_one U hU (by omega) x hp
  have hV : LatticeKappa.IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have mem (t) (ht : dinf t x ≤ h) :
      t ∈ boxR x (fun _ ↦ -(h : ℤ)) (fun _ ↦ (h : ℤ)) := by
    rw [boxR_eq_siteBox]
    exact mem_siteBox.mpr ht
  refine ⟨u, hu, fun i y hy ↦ ?_⟩
  have hy' : dinf (y + unit n i) x ≤ h :=
    (dinf_triangle _ y _).trans (by have := dinf_add_unit y i; omega)
  have he := norm_val_sub_one_le_of_cube hV.gauge (by omega) hL (b := ⟨y, i, true⟩)
    (mem y (by omega)) (mem _ hy')
  refine he.trans ?_
  calc _ ≤ (s : ℝ) * (η * ((s : ℝ)⁻¹) ^ 2) := by gcongr; exact_mod_cast hh
    _ = _ := by field_simp

/-- **The curvature bound on a covered set** in Supplement `eq:cut-holder`, in units of
`s` steps. Assume the plaquette bound and bounded divergence representation of the actual
current on `X` (expected from Core `lem:glued-admissible`) and an `s`-cube in `X` around
each first site of the pairs. No Hölder estimate for the scalar potential is needed. -/
theorem exists_holder_curv_of_current_on {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) {n s : ℕ} [NeZero n],
      0 < s → 4 * s < n →
      ∀ (U : Config N n), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X : Finset (Site n)),
      (∀ μ ν, ∀ y ∈ X, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * ((s : ℝ)⁻¹) ^ 2) →
      ∀ (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n),
      (∀ μ, ∀ y ∈ X, (∀ ν, ‖K ν μ y‖ ≤ η) ∧ ‖ψ y‖ ≤ η ∧ ‖p μ y‖ ≤ η) →
      HolderBoundOn U X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ K i.1 i.2) η D →
      (∀ μ, ∀ y ∈ X, current ((s : ℝ)⁻¹ : ℝ) hG U μ y =
        Ds2 ((s : ℝ)⁻¹ : ℝ) U K μ y + D0 ((s : ℝ)⁻¹ : ℝ) U ψ μ y + p μ y) →
      ∀ (Y : Finset (Site n)), (∀ x ∈ Y, ∀ z : Λ, (∀ i, |z i| ≤ s) → ofs x z ∈ X) →
      (∀ μ ν, ∀ y ∈ Y, ‖curv ((s : ℝ)⁻¹ : ℝ) hG U μ ν y‖ ≤ C * η) ∧
      HolderBoundOn U X Y s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv ((s : ℝ)⁻¹ : ℝ) hG U i.1 i.2) (C * η) D := by
  obtain ⟨C, hC, H⟩ := exists_curv_near hD hD' N Θ
  refine ⟨C + 80 * Real.sqrt N, by positivity, ?_⟩
  intro G hG n s _ hs hn U hU η hη hΘ X hP K ψ p hB hH hJ Y hY
  have mem (x) (hx : x ∈ Y) (y) (hy : dinf y x ≤ s) : y ∈ X := by
    rw [← ofs_displacement x y]
    refine hY x hx _ fun i ↦ ?_
    rw [Int.abs_eq_natAbs, natAbs_displacement, cd_sub_comm]
    exact_mod_cast (cd_le_dinf y x i).trans hy
  have hF (μ ν) (x) (hx : x ∈ X) :=
    norm_curv_le_of_plaq hG hU (by positivity) (hP μ ν x hx)
  refine ⟨fun μ ν x hx ↦ (hF μ ν x (mem x hx x (by simp))).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (N : ℝ)]) hη), ?_⟩
  rintro ⟨μ, ν⟩ x y γ hx hy hγ hd hd' _
  let k := s / 40
  have ht := Real.rpow_nonneg (show 0 ≤ (d1 x y : ℝ) / s by positivity) D
  by_cases hnear : d1 x y ≤ 2 * k
  · have hk : 1 ≤ k := by omega
    have hks : 40 * k ≤ s := by omega
    obtain ⟨u, hu, hL⟩ := exists_gauge_near_of_plaq hU hk hks hn hη (mem x hx) hP
    have hu' (t) := G.unitary _ (hu t)
    have hp (i j) (t) (ht : t ∈ X) := by
      have he := hP i j t ht
      rw [← SupportCont.opNorm_Ad_unitary (hu' t), ← plaq_gauge_sub_one] at he
      exact he
    have hV : LatticeKappa.IsGField G (U.gauge u) := Config.gauge_mem hU hu
    have he := H hG hk hks (by omega) hn _ hV x hη hΘ X (mem x hx) hL hp
      (AdF2 u K) (AdF0 u ψ) (AdF1 u p) (by
        intro i t ht
        simpa only [AdF2, AdF0, AdF1, SupportCont.opNorm_Ad_unitary (hu' t)] using hB i t ht)
      (hH.gauge (fun t _ ↦ hu' t)) (by
        intro i t ht
        rw [current_gauge_of_mem_carrier _ hG U hu, Ds2_gauge, D0_gauge]
        simp only [AdF1, hJ i t ht, Ad_add]) μ ν y γ hγ hnear
    rw [curv_gauge_of_mem_carrier _ hG U hu, AdF2, AdF2, Ad_hol_gauge_sub hγ.isPathFromTo,
      SupportCont.opNorm_Ad_unitary (hu' x)] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hη) ht)
  · have hd₁ : (d1 x y : ℝ) / s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd')
    have hd₂ : 1 / (40 : ℝ) ≤ (d1 x y : ℝ) / s := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
      exact_mod_cast (show s ≤ d1 x y * 40 by omega)
    have hlow := hd₂.trans (InteriorSchauder.le_rpow_self (by positivity) hd₁ hD hD'.le)
    refine (norm_sub_le _ _).trans ?_
    rw [SupportCont.opNorm_Ad_unitary (hol_isU hU.gauge γ)]
    refine (add_le_add (hF μ ν y hy) (hF μ ν x (mem x hx x (by simp)))).trans ?_
    calc _ = 80 * Real.sqrt N * η * (1 / 40) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC

/-- **The curvature bound on a cube** in Supplement `eq:cut-holder`, with the plaquette
and current assumptions of `exists_holder_curv_of_current_on`. Only the first site of
each pair must lie in the inner cube. -/
theorem exists_holder_curv_of_current {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) {n s r : ℕ} [NeZero n],
      0 < s → 4 * (r + s) < n →
      ∀ (U : Config N n), LatticeKappa.IsGField G U → ∀ (x₀ : Site n) {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X : Finset (Site n)), (∀ z : Λ, (∀ i, |z i| ≤ (r + s : ℕ)) → ofs x₀ z ∈ X) →
      (∀ μ ν, ∀ y ∈ X, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * ((s : ℝ)⁻¹) ^ 2) →
      ∀ (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n),
      (∀ μ, ∀ y ∈ X, (∀ ν, ‖K ν μ y‖ ≤ η) ∧ ‖ψ y‖ ≤ η ∧ ‖p μ y‖ ≤ η) →
      HolderBoundOn U X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ K i.1 i.2) η D →
      (∀ μ, ∀ y ∈ X, current ((s : ℝ)⁻¹ : ℝ) hG U μ y =
        Ds2 ((s : ℝ)⁻¹ : ℝ) U K μ y + D0 ((s : ℝ)⁻¹ : ℝ) U ψ μ y + p μ y) →
      ∀ (Y : Finset (Site n)), (∀ y ∈ Y, ∃ z : Λ, (∀ i, |z i| ≤ r) ∧ ofs x₀ z = y) →
      (∀ μ ν, ∀ y ∈ Y, ‖curv ((s : ℝ)⁻¹ : ℝ) hG U μ ν y‖ ≤ C * η) ∧
      HolderBoundOn U X Y s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ curv ((s : ℝ)⁻¹ : ℝ) hG U i.1 i.2) (C * η) D := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_current_on hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG n s r _ hs hn U hU x₀ η hη hΘ X hX hP K ψ p hB hH hJ Y hY
  refine H hG hs (by omega) U hU hη hΘ X hP K ψ p hB hH hJ Y fun x hx z hz ↦ ?_
  obtain ⟨w, hw, rfl⟩ := hY x hx
  rw [ofs_ofs]
  refine hX _ fun i ↦ (abs_add_le _ _).trans ?_
  push_cast
  exact add_le_add (hw i) (hz i)

end CoreLean.WilsonLoop
