module

public import CoreLean.NearDataField
public import CoreLean.NearDataGeom
public import CoreLean.NearDataPoint

@[expose] public section

/-! # `lem:near-data-differences`: the field on a rectangle

Proof of `lem:near-data-differences`, "The field" (`eq:near-data-field`) and "Translations", on the sites used: the
rectangle `z + i'e_ν + ie_μ`, `i, i' ⩽ m`, of the straight paths from a site `z` of `𝖡_c` in the directions of `e = ma₀e_μ`
and `e' = ma₀e_ν` (`m = L^j`), with the plaquettes along them and the boxes of the pairs `(y, y + me_μ)`.

All these sites lie within `(3m + 6)a₀` of `z` (`dist_ef_add_nsmul`, `pairBox_dist`); if that ball lies in `□^{∼4}`
(hence in `□₀`, `cube4_sub_cube0`), the bounds `eq:near-field` of `𝐀` on `□₀` and those of `eq:cube-gauge` of `𝔥` on
`□^{∼4}` give at every such site (`norm_le_sup1On`, `step_le_supGrad`, `step_diff_le_holder`):
`‖𝐀‖ ⩽ α/a_n`, `‖𝔥‖ ⩽ γ/a_{n+1}`, step differences `⩽ a₀G`, `G = α/a_n² + γ/a_{n+1}²`, and differences of steps
between `y` and `y + me_μ` `⩽ a₀H`, `H = (α/a_n²)(m/L^n)^β + (γ/a_{n+1}²)(m/L^{n+1})^β`; with `field_norm_le`,
`field_first_diff`, `field_second_diff` this gives the bounds of `f = a₀^{−1}Ψ(a₀𝐀_ρ, a₀𝔥_ρ)` (`rect_bounds`).
* `rect_dist`, `rect_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete SequenceOperators LatticePaths StepCubes NearDataPsi

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The sites of the rectangle with two extra steps are within `(i' + i + 2)a₀` of `z`. -/
theorem rect_dist (S : SeqDom) (z : Site (SequenceAverages.N0 S)) (μ ν σ τ : Fin 4) (i i' : ℕ) (s t : ℕ)
    (hs : s ≤ 1) (ht : t ≤ 1) :
    dist (S.ef (z + i' • unit _ ν + i • unit _ μ + s • unit _ σ + t • unit _ τ)) (S.ef z) ≤
      ((i' : ℝ) + i + 2) * a0 S := by
  have ha := a0_pos S
  have h1 := dist_ef_add_nsmul S z ν i'
  have h2 := dist_ef_add_nsmul S (z + i' • unit _ ν) μ i
  have h3 := dist_ef_add_nsmul S (z + i' • unit _ ν + i • unit _ μ) σ s
  have h4 := dist_ef_add_nsmul S (z + i' • unit _ ν + i • unit _ μ + s • unit _ σ) τ t
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have t1 := dist_triangle (S.ef (z + i' • unit _ ν + i • unit _ μ + s • unit _ σ + t • unit _ τ))
    (S.ef (z + i' • unit _ ν + i • unit _ μ + s • unit _ σ)) (S.ef z)
  have t2 := dist_triangle (S.ef (z + i' • unit _ ν + i • unit _ μ + s • unit _ σ))
    (S.ef (z + i' • unit _ ν + i • unit _ μ)) (S.ef z)
  have t3 := dist_triangle (S.ef (z + i' • unit _ ν + i • unit _ μ)) (S.ef (z + i' • unit _ ν)) (S.ef z)
  nlinarith only [h1, h2, h3, h4, t1, t2, t3, hs', ht', ha]

open Classical in
/-- **The bounds of the field on the rectangle** (see the module documentation). -/
theorem rect_bounds (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (A h : Form1 N (SequenceAverages.N0 S)) (ρ μ ν : Fin 4) (m : ℕ) (hm : m ≤ S.L ^ n)
    (z : Site (SequenceAverages.N0 S))
    (hball : ∀ w, dist w (S.ef z) ≤ (3 * m + 6) * a0 S → w ∈ cube4 S n k)
    {α γ β : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hA0 : sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α)
    (hA1 : sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α)
    (hA2 : sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α)
    (hh0 : sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ)
    (hh1 : sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ)
    (hh2 : sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ)
    (hsA : a0 S * (α / sp S.L S.k n) ≤ 1 / 128) (hsh : a0 S * (γ / sp S.L S.k (n + 1)) ≤ 1 / 128) :
    let F := fieldF (a0 S) (A ρ) (h ρ)
    let u := unit (SequenceAverages.N0 S) μ
    let u' := unit (SequenceAverages.N0 S) ν
    let G := α / sp S.L S.k n ^ 2 + γ / sp S.L S.k (n + 1) ^ 2
    let H := α / sp S.L S.k n ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ n) ^ β +
      γ / sp S.L S.k (n + 1) ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ β
    (∀ i ≤ m, ∀ i' ≤ m, ‖F (z + i' • u' + i • u)‖ ≤ 9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1)) ∧
    (∀ i' ≤ m, ‖F (z + i' • u' + m • u) - F (z + i' • u')‖ ≤ m * (18 * a0 S * G)) ∧
    ‖F (z + m • u + m • u') - F (z + m • u)‖ ≤ m * (18 * a0 S * G) ∧
    ‖F (z + m • u + m • u') - F (z + m • u) - F (z + m • u') + F z‖ ≤
      m * (2560 * a0 S * (m * (a0 S * G)) * (a0 S * G) + 20 * (a0 S * H)) := by
  intro F u u' G H
  have ha := a0_pos S
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have h40 := cube4_sub_cube0 S (by omega : n ≤ S.k) k
  -- membership of the sites near `z`
  have hin : ∀ (i i' s t : ℕ) (σ τ : Fin 4), i ≤ m → i' ≤ m → s ≤ 1 → t ≤ 1 →
      S.ef (z + i' • u' + i • u + s • unit _ σ + t • unit _ τ) ∈ cube4 S n k := fun i i' s t σ τ hi hi' hs ht =>
    hball _ ((rect_dist S z μ ν σ τ i i' s t hs ht).trans (by
      have : (i' : ℝ) + i ≤ 2 * m := by
        have h1 : (i : ℝ) ≤ m := by exact_mod_cast hi
        have h2 : (i' : ℝ) ≤ m := by exact_mod_cast hi'
        linarith only [h1, h2]
      nlinarith only [this, ha]))
  have hin0 : ∀ (i i' : ℕ), i ≤ m → i' ≤ m → S.ef (z + i' • u' + i • u) ∈ cube4 S n k := fun i i' hi hi' => by
    simpa using hin i i' 0 0 μ μ hi hi' (Nat.zero_le _) (Nat.zero_le _)
  have hin1 : ∀ (i i' : ℕ) (σ : Fin 4), i ≤ m → i' ≤ m →
      S.ef (z + i' • u' + i • u + unit _ σ) ∈ cube4 S n k := fun i i' σ hi hi' => by
    simpa using hin i i' 1 0 σ μ hi hi' le_rfl (Nat.zero_le _)
  have hin2 : ∀ (i i' : ℕ) (σ τ : Fin 4), i ≤ m → i' ≤ m →
      S.ef (z + i' • u' + i • u + unit _ σ + unit _ τ) ∈ cube4 S n k := fun i i' σ τ hi hi' => by
    simpa using hin i i' 1 1 σ τ hi hi' le_rfl le_rfl
  -- the bounds of `𝐀` and `𝔥` at the sites
  have hsupA : ∀ y, S.ef y ∈ cube4 S n k → S.ef (y + unit _ ρ) ∈ cube4 S n k → ‖A ρ y‖ ≤ α / sp S.L S.k n :=
    fun y h1 h2 => by
      rw [le_div_iff₀ hspn]
      have := norm_le_sup1On S (X := cube0 S n k) A (ρ := ρ) (y := y) ⟨h40 h1, h40 h2⟩
      nlinarith only [this, hA0, hspn]
  have hsuph : ∀ y, S.ef y ∈ cube4 S n k → S.ef (y + unit _ ρ) ∈ cube4 S n k →
      ‖h ρ y‖ ≤ γ / sp S.L S.k (n + 1) := fun y h1 h2 => by
    rw [le_div_iff₀ hspn1]
    have := norm_le_sup1On S (X := cube4 S n k) h (ρ := ρ) (y := y) ⟨h1, h2⟩
    nlinarith only [this, hh0, hspn1]
  have hGA : α / sp S.L S.k n ^ 2 ≤ G := le_add_of_nonneg_right (by positivity)
  have hGh : γ / sp S.L S.k (n + 1) ^ 2 ≤ G := le_add_of_nonneg_left (by positivity)
  have hstepA : ∀ (y : Site (SequenceAverages.N0 S)) (σ : Fin 4), S.ef y ∈ cube4 S n k →
      S.ef (y + unit _ σ) ∈ cube4 S n k → S.ef (y + unit _ ρ) ∈ cube4 S n k →
      S.ef (y + unit _ σ + unit _ ρ) ∈ cube4 S n k → ‖A ρ (y + unit _ σ) - A ρ y‖ ≤ a0 S * G :=
    fun y σ h1 h2 h3 h4 => by
      have := step_le_supGrad S (X := cube0 S n k) A (μ := σ) (ρ := ρ) (y := y) ⟨h40 h1, h40 h2, h40 h3, h40 h4⟩
      have hs : supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α / sp S.L S.k n ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hA1]
      exact this.trans (mul_le_mul_of_nonneg_left (hs.trans hGA) ha.le)
  have hsteph : ∀ (y : Site (SequenceAverages.N0 S)) (σ : Fin 4), S.ef y ∈ cube4 S n k →
      S.ef (y + unit _ σ) ∈ cube4 S n k → S.ef (y + unit _ ρ) ∈ cube4 S n k →
      S.ef (y + unit _ σ + unit _ ρ) ∈ cube4 S n k → ‖h ρ (y + unit _ σ) - h ρ y‖ ≤ a0 S * G :=
    fun y σ h1 h2 h3 h4 => by
      have := step_le_supGrad S (X := cube4 S n k) h (μ := σ) (ρ := ρ) (y := y) ⟨h1, h2, h3, h4⟩
      have hs : supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ / sp S.L S.k (n + 1) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hh1]
      exact this.trans (mul_le_mul_of_nonneg_left (hs.trans hGh) ha.le)
  -- the smallness of `a₀𝐀`, `a₀𝔥` on the rectangle
  have hsmall : ∀ i ≤ m, ∀ i' ≤ m, a0 S * ‖A ρ (z + i' • u' + i • u)‖ ≤ 1 / 128 ∧
      a0 S * ‖h ρ (z + i' • u' + i • u)‖ ≤ 1 / 128 := fun i hi i' hi' =>
    ⟨(mul_le_mul_of_nonneg_left (hsupA _ (hin0 i i' hi hi') (hin1 i i' ρ hi hi')) ha.le).trans hsA,
      (mul_le_mul_of_nonneg_left (hsuph _ (hin0 i i' hi hi') (hin1 i i' ρ hi hi')) ha.le).trans hsh⟩
  have hsmall32 : ∀ i ≤ m, ∀ i' ≤ m, a0 S * ‖A ρ (z + i' • u' + i • u)‖ ≤ 1 / 32 ∧
      a0 S * ‖h ρ (z + i' • u' + i • u)‖ ≤ 1 / 32 := fun i hi i' hi' =>
    ⟨(hsmall i hi i' hi').1.trans (by norm_num), (hsmall i hi i' hi').2.trans (by norm_num)⟩
  -- the steps along the rows (direction `u`) and along the columns (direction `u'`)
  have hrow : ∀ i < m, ∀ i' ≤ m, ‖A ρ (z + i' • u' + (i + 1) • u) - A ρ (z + i' • u' + i • u)‖ ≤ a0 S * G ∧
      ‖h ρ (z + i' • u' + (i + 1) • u) - h ρ (z + i' • u' + i • u)‖ ≤ a0 S * G := fun i hi i' hi' => by
    have e : z + i' • u' + (i + 1) • u = z + i' • u' + i • u + unit _ μ := by rw [add_smul, one_smul, ← add_assoc]
    rw [e]
    have h1 := hin0 i i' hi.le hi'
    have h2 : S.ef (z + i' • u' + i • u + unit _ μ) ∈ cube4 S n k := by
      have := hin0 (i + 1) i' hi hi'; rwa [e] at this
    have h3 := hin1 i i' ρ hi.le hi'
    have h4 := hin2 i i' μ ρ hi.le hi'
    exact ⟨hstepA _ μ h1 h2 h3 h4, hsteph _ μ h1 h2 h3 h4⟩
  have hcolpt : ∀ i ≤ m, ∀ i' < m, ∀ (s : ℕ), s ≤ 1 →
      S.ef (z + i' • u' + i • u + u' + s • unit _ ρ) ∈ cube4 S n k := fun i hi i' hi' s hs => by
    have e : z + i' • u' + i • u + u' = z + (i' + 1) • u' + i • u := by rw [add_smul, one_smul]; abel
    rw [e]
    simpa using hin i (i' + 1) s 0 ρ ρ hi hi' hs (Nat.zero_le _)
  have hcol : ∀ i ≤ m, ∀ i' < m, ‖A ρ (z + i' • u' + i • u + u') - A ρ (z + i' • u' + i • u)‖ ≤ a0 S * G ∧
      ‖h ρ (z + i' • u' + i • u + u') - h ρ (z + i' • u' + i • u)‖ ≤ a0 S * G := fun i hi i' hi' => by
    have h1 := hin0 i i' hi hi'.le
    have h2 : S.ef (z + i' • u' + i • u + unit _ ν) ∈ cube4 S n k := by simpa using hcolpt i hi i' hi' 0 (Nat.zero_le _)
    have h3 := hin1 i i' ρ hi hi'.le
    have h4 : S.ef (z + i' • u' + i • u + unit _ ν + unit _ ρ) ∈ cube4 S n k := by
      simpa using hcolpt i hi i' hi' 1 le_rfl
    exact ⟨hstepA _ ν h1 h2 h3 h4, hsteph _ ν h1 h2 h3 h4⟩
  -- the differences of the column steps between `y` and `y + mu` (the Hölder bounds)
  have hHA : holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α / sp S.L S.k n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hA2]
  have hHh : holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ / sp S.L S.k (n + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hh2]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hHold : ∀ i' < m,
      ‖(A ρ (z + i' • u' + m • u + u') - A ρ (z + i' • u' + m • u)) - (A ρ (z + i' • u' + u') - A ρ (z + i' • u'))‖ ≤
        a0 S * H ∧
      ‖(h ρ (z + i' • u' + m • u + u') - h ρ (z + i' • u' + m • u)) - (h ρ (z + i' • u' + u') - h ρ (z + i' • u'))‖ ≤
        a0 S * H := fun i' hi' => by
    have hd1 : Blocks.d1 (z + i' • u') (z + i' • u' + m • u) ≤ m := d1_add_nsmul_unit_le _ m μ
    have hdinf : Blocks.dinf (z + i' • u') (z + i' • u' + m • u) ≤ m := dinf_add_nsmul_unit_le _ m μ
    have hy0 : dist (S.ef (z + i' • u')) (S.ef z) ≤ (i' : ℝ) * a0 S := dist_ef_add_nsmul S z ν i'
    have hi'm : (i' : ℝ) ≤ m := by exact_mod_cast hi'.le
    -- the box of the pair `(y, y + mu)` lies within `(m + 2)a₀` of `y`, hence in `□^{∼4}`
    have hbox : pairBox S (squareOffsets ν ρ) (squareOffsets_nonempty _ _) (z + i' • u') (z + i' • u' + m • u) ⊆
        cube4 S n k := fun w hw => by
      have hw' := pairBox_dist S (squareOffsets_nonempty ν ρ) (squareOffsets_bound ν ρ) (z + i' • u')
        (z + i' • u' + m • u) w hw
      have hdi : (Blocks.dinf (z + i' • u') (z + i' • u' + m • u) : ℝ) ≤ m := by exact_mod_cast hdinf
      refine hball w ?_
      have := dist_triangle w (S.ef (z + i' • u')) (S.ef z)
      rw [dist_comm w (S.ef (z + i' • u'))] at this
      nlinarith only [this, hw', hy0, hdi, hi'm, ha]
    have hpowle : ∀ l : ℕ, ((Blocks.d1 (z + i' • u') (z + i' • u' + m • u) : ℝ) / (S.L : ℝ) ^ l) ^ β ≤
        ((m : ℝ) / (S.L : ℝ) ^ l) ^ β := fun l => by
      apply Real.rpow_le_rpow (by positivity) _ hβ
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd1) (by positivity)
    have hLn : (m : ℕ) ≤ S.L ^ (n + 1) := hm.trans (Nat.pow_le_pow_right S.Lpos (Nat.le_succ n))
    have hA' := step_diff_le_holder S (by positivity) A hHA ν ρ (z + i' • u') (z + i' • u' + m • u)
      (hbox.trans h40) (hd1.trans hm)
    have hh' := step_diff_le_holder S (by positivity) h hHh ν ρ (z + i' • u') (z + i' • u' + m • u) hbox
      (hd1.trans hLn)
    have hHA' : α / sp S.L S.k n ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ n) ^ β ≤ H :=
      le_add_of_nonneg_right (by positivity)
    have hHh' : γ / sp S.L S.k (n + 1) ^ 2 * ((m : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ β ≤ H :=
      le_add_of_nonneg_left (by positivity)
    refine ⟨hA'.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hHA') ha.le),
      hh'.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hHh') ha.le)⟩
    · exact mul_le_mul_of_nonneg_left (hpowle n) (by positivity)
    · exact mul_le_mul_of_nonneg_left (hpowle (n + 1)) (by positivity)
  -- the conclusions
  refine ⟨fun i hi i' hi' => ?_, fun i' hi' => ?_, ?_, ?_⟩
  · refine (field_norm_le ha (A ρ) (h ρ) (hsmall32 i hi i' hi').1 (hsmall32 i hi i' hi').2).trans ?_
    have h1 := hsupA _ (hin0 i i' hi hi') (hin1 i i' ρ hi hi')
    have h2 := hsuph _ (hin0 i i' hi hi') (hin1 i i' ρ hi hi')
    linarith only [h1, h2]
  · exact field_first_diff ha (A ρ) (h ρ) (z + i' • u') u m (fun i hi => hsmall32 i hi i' hi')
      (fun i hi => hrow i hi i' hi')
  · have e : ∀ i' : ℕ, z + m • u + i' • u' = z + i' • u' + m • u := fun i' => by abel
    refine field_first_diff ha (A ρ) (h ρ) (z + m • u) u' m (fun i' hi' => ?_) (fun i' hi' => ?_)
    · rw [e]; exact hsmall32 m le_rfl i' hi'
    · have e2 : z + m • u + (i' + 1) • u' = z + i' • u' + m • u + u' := by rw [add_smul, one_smul]; abel
      rw [e2, e]
      exact hcol m le_rfl i' hi'
  · exact field_second_diff ha (A ρ) (h ρ) z u u' m m (fun i hi i' hi' => hsmall i hi i' hi') hrow
      (fun i' hi' => hcol m le_rfl i' hi') hHold

end RetainedSmallField
end CoreLean

end
