module

public import CoreLean.WalkDirichletTransportRegion

@[expose] public section

/-! Wide-class plaquette bounds using the actual lifted boxes near a Dirichlet domain. -/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Blocks
namespace DomSeq

variable {N : ℕ} [NeZero N] (S : DomSeq N) {K : ℕ}
local notation "Mat" => Matrix (Fin K) (Fin K) ℂ
local notation "GLN" => Matˣ
-- The wide gauge is chosen on the lifted box containing a corner of smallest scale.
/-- The wide-class plaquette estimate from coverage of the actual
lifted boxes at the retained sites. -/
theorem wide_plaquettes_of_box_coverage {G : GaugeGroup K} [NeZero K] {m : ℕ}
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ m ≤ S.RM) {U : Config K N} {α₀ : ℝ} (hα0 : 0 ≤ α₀)
    (hα : 320 * S.L * (S.L : ℝ) ^ m * α₀ ≤ 1) {R Dp : Set (Pt N)} {two : Bool}
    (hreg : S.RegWide G m U α₀ R two)
    (hbox : ∀ w : Zp, proj (N := N) w ∈ Dp →
      ∀ z ∈ Box (S.boxCorner (S.sc (proj w) + m) w) (10 * S.L ^ (S.sc (proj w) + m)),
        proj z ∈ R)
    {j : ℕ} (μ ν : Fin 4)
    {x : Pt N} (hp : x ∈ S.Ω j ∧ x + unit N μ ∈ S.Ω j ∧ x + unit N ν ∈ S.Ω j ∧
      x + unit N μ + unit N ν ∈ S.Ω j)
    (hpD : x ∈ Dp ∧ x + unit N μ ∈ Dp ∧ x + unit N ν ∈ Dp ∧ x + unit N μ + unit N ν ∈ Dp) :
    hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤
      30 * S.L ^ 3 * (S.L : ℝ) ^ m * α₀ / ((S.L : ℝ) ^ j) ^ 2 := by
  have hL := S.L_pos
  have hL1 : (1 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 1 ≤ S.L)
  -- the lifted corners
  set xt : Zp := fun κ => ((x κ).val : ℤ)
  have hxt : proj (N := N) xt = x := by funext κ; simp [proj, xt]
  have p1 : proj (N := N) (xt + ez μ) = x + unit N μ := by rw [proj_add_ez, hxt]
  have p2 : proj (N := N) (xt + ez ν) = x + unit N ν := by rw [proj_add_ez, hxt]
  have p3 : proj (N := N) (xt + ez μ + ez ν) = x + unit N μ + unit N ν := by
    rw [proj_add_ez, proj_add_ez, hxt]
  set C : Finset Zp := {xt, xt + ez μ, xt + ez ν, xt + ez μ + ez ν}
  -- a corner of the smallest scale
  obtain ⟨w, hw, -⟩ := Finset.exists_min_image C (fun w => S.sc (proj (N := N) w)) ⟨xt, by simp [C]⟩
  set i := S.sc (proj (N := N) w)
  have hji : j ≤ i := by
    simp only [C, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (S.mem_iff _ _).mp (by rw [hxt]; exact hp.1)
    · exact (S.mem_iff _ _).mp (by rw [p1]; exact hp.2.1)
    · exact (S.mem_iff _ _).mp (by rw [p2]; exact hp.2.2.1)
    · exact (S.mem_iff _ _).mp (by rw [p3]; exact hp.2.2.2)
  -- the corners lie in the box around `w`
  have hc : ∀ c ∈ C, ∀ κ, 0 ≤ c κ - xt κ ∧ c κ - xt κ ≤ 2 := by
    intro c hc κ
    simp only [C, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · simp
    · simp only [ez, Pi.add_apply, Pi.single_apply, add_sub_cancel_left]; split_ifs <;> omega
    · simp only [ez, Pi.add_apply, Pi.single_apply, add_sub_cancel_left]; split_ifs <;> omega
    · simp only [ez, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  have hwD : proj (N := N) w ∈ Dp := by
    simp only [C, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hxt]; exact hpD.1
    · rw [p1]; exact hpD.2.1
    · rw [p2]; exact hpD.2.2.1
    · rw [p3]; exact hpD.2.2.2
  obtain ⟨u, A, hu, hA, hdA, -⟩ := S.wide_cube hRM hα0 hreg w (hbox w hwD)
  have hinbox : ∀ c ∈ C, c ∈ Box (S.boxCorner (i + m) w) (10 * S.L ^ (i + m)) := fun c hcC =>
    S.mem_box_of_near w c (r := 2) (by
      have : 1 ≤ S.L ^ (i + m) := Nat.one_le_pow _ _ (by have := S.three_le_L; omega)
      omega) (fun κ => by have h1 := hc c hcC κ; have h2 := hc w hw κ; omega)
  have b0 := hinbox xt (by simp [C])
  have b1 := hinbox (xt + ez μ) (by simp [C])
  have b2 := hinbox (xt + ez ν) (by simp [C])
  have b3 := hinbox (xt + ez μ + ez ν) (by simp [C])
  have e21 : xt + ez ν + ez μ = xt + ez μ + ez ν := by abel
  -- the gauge relations on the four bonds
  obtain ⟨-, g1, n1⟩ := hA μ xt b0 b1
  obtain ⟨-, g2, n2⟩ := hA ν (xt + ez μ) b1 b3
  obtain ⟨-, g3, n3⟩ := hA μ (xt + ez ν) b2 (by rw [e21]; exact b3)
  obtain ⟨-, g4, n4⟩ := hA ν xt b0 b2
  rw [hxt] at g1 g4
  rw [p1] at g2
  rw [p2, e21] at g3
  -- `U^u(∂p) = e^{iA₁} e^{iA₂'} e^{-iA₁'} e^{-iA₂}`
  have hP : u xt * plaq U μ ν x * (u xt)⁻¹ =
      expU (Complex.I • A μ xt) * expU (Complex.I • A ν (xt + ez μ)) *
        (expU (Complex.I • A μ (xt + ez ν)))⁻¹ * (expU (Complex.I • A ν xt))⁻¹ := by
    rw [← g1, ← g2, ← g3, ← g4, plaq_eq]
    group
  set P : Mat := ((u xt * plaq U μ ν x * (u xt)⁻¹ : GLN) : Mat)
  have hPexp : P = NormedSpace.exp (Complex.I • A μ xt) *
      NormedSpace.exp (Complex.I • A ν (xt + ez μ)) *
      NormedSpace.exp (Complex.I • -A μ (xt + ez ν)) * NormedSpace.exp (Complex.I • -A ν xt) := by
    simp only [P]
    rw [hP]
    simp only [Units.val_mul, expU_val, expU_inv_val, smul_neg]
  -- the truncation of the product
  obtain ⟨-, hQ, hR⟩ := (((trunc_exp (A μ xt)).mul (norm_nonneg _) (norm_nonneg _)
    (trunc_exp (A ν (xt + ez μ)))).mul (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    (trunc_exp (-A μ (xt + ez ν)))).mul
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    (trunc_exp (-A ν xt))
  rw [← hPexp] at hR
  set s := ‖A μ xt‖ + ‖A ν (xt + ez μ)‖ + ‖-A μ (xt + ez ν)‖ + ‖-A ν xt‖
  set Sv := A μ xt + A ν (xt + ez μ) - A μ (xt + ez ν) - A ν xt
  -- the bounds of `A` and of its differences
  set B := 10 * S.L * (S.L : ℝ) ^ m * α₀
  have hp' : (0 : ℝ) < (S.L : ℝ) ^ (i - 1) := pow_pos hL _
  have hB0 : 0 ≤ B := by positivity
  have hBA : B / (S.L : ℝ) ^ (i - 1) ≤ 1 / 32 := by
    rw [div_le_iff₀ hp']
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (i - 1) := one_le_pow₀ hL1
    have h2 : B ≤ 1 / 32 := by simp only [B]; linarith
    nlinarith
  have hs : s ≤ 4 * (B / (S.L : ℝ) ^ (i - 1)) := by
    simp only [s, norm_neg]; linarith
  have hs0 : 0 ≤ s := by positivity
  have hS : ‖Sv‖ ≤ 2 * (B / (S.L : ℝ) ^ (2 * (i - 1))) := by
    have d1 := hdA μ ν xt b0 b1 b2 b3
    have d2 := hdA ν μ xt b0 b2 b1 (by rw [e21]; exact b3)
    have e : Sv = (A ν (xt + ez μ) - A ν xt) - (A μ (xt + ez ν) - A μ xt) := by
      simp only [Sv]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hPm1 : ‖P - 1‖ ≤ ‖Sv‖ + s ^ 2 := by
    set Lp := Complex.I • A μ xt + Complex.I • A ν (xt + ez μ) + Complex.I • -A μ (xt + ez ν) +
      Complex.I • -A ν xt
    have hLp : Lp = Complex.I • Sv := by simp only [Lp, Sv, smul_add, smul_sub, smul_neg]; abel
    have key : ∀ Qm : Mat, ‖P - (1 + Lp + Qm)‖ ≤ phi3 s → ‖Qm‖ ≤ s ^ 2 / 2 →
        ‖P - 1‖ ≤ ‖Sv‖ + s ^ 2 := by
      intro Qm h1 h2
      have e : P - 1 = Lp + Qm + (P - (1 + Lp + Qm)) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      have hnL : ‖Lp‖ = ‖Sv‖ := by rw [hLp, norm_I_smul]
      have := phi3_add_le hs0 (by linarith)
      linarith
    exact key _ hR hQ
  -- the plaquette
  have hu0 : ((u xt : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin K) ℂ := G.unitary _ (hu xt b0)
  have hconj : ((plaq U μ ν x : GLN) : Mat) - 1 =
      (((u xt)⁻¹ : GLN) : Mat) * (P - 1) * ((u xt : GLN) : Mat) := by
    simp only [P, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc _ (((u xt)⁻¹ : GLN) : Mat), Units.inv_mul, Matrix.mul_one]
  rw [hconj, hs_unitary_mul _ _ _ (SupportCont.unitary_inv hu0) hu0]
  refine (hs_le_opNorm (NeZero.pos K) _).trans (hPm1.trans ?_)
  -- the constants
  have hLi : (S.L : ℝ) ^ (2 * i) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (i - 1)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLj : ((S.L : ℝ) ^ j) ^ 2 ≤ (S.L : ℝ) ^ (2 * i) := by
    rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ hL1 (by omega)
  have hp2 : (0 : ℝ) < (S.L : ℝ) ^ (2 * (i - 1)) := pow_pos hL _
  have hpj : (0 : ℝ) < ((S.L : ℝ) ^ j) ^ 2 := by positivity
  have hsq : s ^ 2 ≤ 16 * B ^ 2 / (S.L : ℝ) ^ (2 * (i - 1)) := by
    have : s ^ 2 ≤ (4 * (B / (S.L : ℝ) ^ (i - 1))) ^ 2 := pow_le_pow_left₀ hs0 hs 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, div_pow, ← pow_mul, mul_comm (i - 1) 2]; ring
  have hB2 : 16 * B ^ 2 ≤ B := by
    have : 16 * B ≤ 1 := by simp only [B]; linarith
    nlinarith
  calc ‖Sv‖ + s ^ 2 ≤ 2 * (B / (S.L : ℝ) ^ (2 * (i - 1))) + 16 * B ^ 2 / (S.L : ℝ) ^ (2 * (i - 1)) :=
        add_le_add hS hsq
    _ ≤ 3 * B / (S.L : ℝ) ^ (2 * (i - 1)) := by
        rw [show 2 * (B / (S.L : ℝ) ^ (2 * (i - 1))) + 16 * B ^ 2 / (S.L : ℝ) ^ (2 * (i - 1)) =
          (2 * B + 16 * B ^ 2) / (S.L : ℝ) ^ (2 * (i - 1)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hp2.le
    _ ≤ 3 * B * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ (2 * i) := by
        rw [div_le_div_iff₀ hp2 (pow_pos hL _)]
        nlinarith [mul_le_mul_of_nonneg_left hLi (by positivity : (0 : ℝ) ≤ 3 * B)]
    _ ≤ 3 * B * (S.L : ℝ) ^ 2 / ((S.L : ℝ) ^ j) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hpj hLj
    _ = 30 * S.L ^ 3 * (S.L : ℝ) ^ m * α₀ / ((S.L : ℝ) ^ j) ^ 2 := by simp only [B]; ring

end DomSeq
end Blocks

namespace WalkLocal
open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox

variable {S : SeqDom} {N : ℕ} [NeZero N] {ΩD : Set (Tor (ellT S.L S.mT))}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The wide-class plaquette estimate near the retained fine sites. -/
theorem wide_plaquettes_retained {G : GaugeGroup N} (hwide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ} (hα0 : 0 ≤ α₀)
    (hα : 320 * S.L * (S.L : ℝ) ^ S.mM * α₀ ≤ 1)
    (hreg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    {j : ℕ} (μ ν : Fin 4) {x : Fine}
    (hp : x ∈ S.toDomSeq.Ω j ∧ x + unit _ μ ∈ S.toDomSeq.Ω j ∧
      x + unit _ ν ∈ S.toDomSeq.Ω j ∧ x + unit _ μ + unit _ ν ∈ S.toDomSeq.Ω j)
    (hx : (x : Fine) ∈ nearD S (S.ef ⁻¹' ΩD) ∧ x + unit _ μ ∈ nearD S (S.ef ⁻¹' ΩD) ∧
      x + unit _ ν ∈ nearD S (S.ef ⁻¹' ΩD) ∧ x + unit _ μ + unit _ ν ∈ nearD S (S.ef ⁻¹' ΩD)) :
    hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤
      30 * S.L ^ 3 * (S.L : ℝ) ^ S.mM * α₀ / ((S.L : ℝ) ^ j) ^ 2 :=
  S.toDomSeq.wide_plaquettes_of_box_coverage hRM hα0 hα hreg
    (fun w hw => dirichlet_regular_box_of_near hwide (w := w) hw) μ ν hp hx

end WalkLocal
end CoreLean
end
