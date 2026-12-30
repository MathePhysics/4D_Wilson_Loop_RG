module

public import CoreLean.WilsonLoop.Core.ComplexGaugeTerm
public import CoreLean.WilsonLoop.Core.LinearGaugeSplit
public import CoreLean.WilsonLoop.Core.SlowGaugeForms

/-!
# A pair in the linear gauge about a site

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The linear gauge" and "The affine part": the pair of a field and a second entry on a set `X`, transformed by the linear gauge about a site `x₀` with the coefficients `C`, and its size.

* `norm_linExp_crdAt_sub_le`: the exponent varies slowly.
* `gaugedPair`, `nearPair_gaugedPair`: the transform as a pair of forms on the lattice.
* `isFieldOfSize_one_of_lattice`: the size of a field from the bounds of its products with the spacing.
* `isNearSize_gaugedPair`: the size of the transform.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Lattice

variable {n : ℕ} [NeZero n] {a m s : ℝ} {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {x₀ x x' : Site n} {D : ℕ}

theorem natAbs_crdAt_le (hx : d1 x₀ x ≤ D) (κ : Fin 4) : (crdAt x₀ x κ).natAbs ≤ D := by
  refine le_trans ?_ ((d1_comm x x₀).trans_le hx)
  exact single_le_sum (f := fun ν ↦ cd (x ν - x₀ ν)) (fun _ _ ↦ Nat.zero_le _) (mem_univ κ)

/-- The difference of the coordinates of two sites of the ball is that of the sites. -/
theorem crdAt_sub_crdAt (hD : 4 * D < n) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ x' ≤ D) (κ : Fin 4) : crdAt x₀ x' κ - crdAt x₀ x κ = (x' κ - x κ).valMinAbs := by
  have h1 := natAbs_crdAt_le hx κ
  have h2 := natAbs_crdAt_le hx' κ
  refine ((ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩).symm
  · unfold crdAt
    push_cast [ZMod.coe_valMinAbs]
    abel
  · omega
  · omega

/-- **The exponent varies slowly**: its increment between two sites of the ball is at most `m|x - x'|₁/s`. -/
theorem norm_linExp_crdAt_sub_le (ha : 0 < a) (hD : 4 * D < n) (hC : ∀ ν, a * ‖C ν‖ ≤ m / s) (hx : d1 x₀ x ≤ D) (hx' : d1 x₀ x' ≤ D) : ‖linExp a C (crdAt x₀) x' - linExp a C (crdAt x₀) x‖ ≤ m * ((d1 x x' : ℝ) / s) := by
  have e : linExp a C (crdAt x₀) x' - linExp a C (crdAt x₀) x = ∑ ν, ((a * ((x' ν - x ν).valMinAbs : ℝ) : ℝ) : ℂ) • C ν := by
    unfold linExp
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [← sub_smul, ← crdAt_sub_crdAt hD hx hx' ν]
    congr 1
    push_cast
    ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ ν ∈ (univ : Finset (Fin 4)), ‖((a * ((x' ν - x ν).valMinAbs : ℝ) : ℝ) : ℂ) • C ν‖ ≤ (cd (x' ν - x ν) : ℝ) * (m / s) := fun ν _ ↦ by
    rw [norm_smul, Complex.norm_real, norm_mul, Real.norm_of_nonneg ha.le, mul_comm a, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hC ν) (norm_nonneg _) |>.trans_eq ?_
    congr 1
    rw [Real.norm_eq_abs, cd, Nat.cast_natAbs, Int.cast_abs]
  refine (sum_le_sum h).trans_eq ?_
  rw [← sum_mul, d1_comm x x', d1, Nat.cast_sum]
  ring

theorem AdE_zero (Z : Mat) : AdE (0 : Mat) Z = Z := by
  rw [AdE_apply, smul_zero, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]

theorem linExp_crdAt_self (a : ℝ) (C : Fin 4 → Mat) (x₀ : Site n) : linExp a C (crdAt x₀) x₀ = 0 := sum_eq_zero fun ν _ ↦ by simp [crdAt]

/-- **A pair on `X` in the linear gauge** about `x₀` with the coefficients `C`, as forms on the lattice. -/
def gaugedPair (a : ℝ) (C : Fin 4 → Mat) (x₀ : Site n) (A : Form1 N n) (X : Finset (Site n)) (J : bondsIn X → Mat) : Form1 N n × Form1 N n :=
  (fun ν x ↦ if (ν, x) ∈ bondsIn X then gaugedAt a C x₀ A ν x else 0, Form1.ofBondsIn X fun b ↦ Ad (expU (Complex.I • linExp a C (crdAt x₀) b.1.2)) (J b))

theorem gaugedPair_snd_apply {A : Form1 N n} {X : Finset (Site n)} (J : bondsIn X → Mat) (b : bondsIn X) : (gaugedPair a C x₀ A X J).2 b.1.1 b.1.2 = Ad (expU (Complex.I • linExp a C (crdAt x₀) b.1.2)) (J b) :=
  Form1.ofBondsIn_apply (fun b : bondsIn X ↦ Ad (expU (Complex.I • linExp a C (crdAt x₀) b.1.2)) (J b)) b

/-- The transform of the pair by `e^{iμ}` is the pair of the forms. -/
theorem nearPair_gaugedPair [NeZero N] (ha : 0 < a) (hD : 2 * (D + 1) < n) {A : Form1 N n} {X : Finset (Site n)} (hX : ∀ x ∈ X, d1 x₀ x ≤ D) {q : PairOn N X} (hq : ∀ b, q.U b = expU ((Complex.I * (a : ℂ)) • A b.1.1 b.1.2))
    (h1 : ∀ x ∈ X, ‖linExp a C (crdAt x₀) x‖ ≤ 1 / 64) (h2 : ∀ ν, a * ‖C ν‖ ≤ 1 / 64) (h3 : ∀ ν, ∀ x ∈ X, a * ‖(A ν x - C ν : Mat)‖ ≤ 1 / 64) :
    nearPair (a : ℂ) X (gaugedPair a C x₀ A X q.J).1 (gaugedPair a C x₀ A X q.J).2 = q.gauge fun x ↦ expU (Complex.I • linExp a C (crdAt x₀) x) := by
  refine PairOn.ext ?_ ?_ <;> funext b
  · obtain ⟨b1, b2⟩ := mem_bondsIn.1 b.2
    rw [PairOn.gauge_U, hq]
    change expU ((Complex.I * (a : ℂ)) • (if (b.1.1, b.1.2) ∈ bondsIn X then gaugedAt a C x₀ A b.1.1 b.1.2 else 0)) = _
    rw [ite_eq_left (show (b.1.1, b.1.2) ∈ bondsIn X from b.2)]
    exact expU_gaugedAt ha hD (hX _ b1) (hX _ b2) (h1 _ b1) (h2 _) (h3 _ _ b1)
  · exact gaugedPair_snd_apply (A := A) q.J b

end Lattice

section Scale

variable {S : Scales} {X : Finset (Site S.size)} {j : ℕ} {ρ : ℝ}

/-- **The size of a field at the trivial configuration** from the bounds of its products with the spacing. -/
theorem isFieldOfSize_one_of_lattice {B : Form1 N S.size} (h1 : ∀ b ∈ bondsIn X, S.spacing 0 * ‖B b.1 b.2‖ ≤ ρ / S.L ^ j)
    (h2 : ∀ κ ν x, plaqCorners x κ ν ⊆ X → S.spacing 0 * ‖(B ν (x + unit S.size κ) - B ν x : Mat)‖ ≤ ρ / ((S.L : ℝ) ^ j) ^ 2) : IsFieldOfSize S 1 X j ρ B := by
  have h0 := S.spacing_pos 0
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hLj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  refine ⟨fun b hb ↦ ?_, fun x κ ν hx ↦ ?_⟩
  · rw [hLj, mul_assoc]
    exact (le_div_iff₀' hL).1 (h1 b hb)
  · have e : ‖Dfw (S.spacing 0 : ℂ) 1 κ (B ν) x‖ = (S.spacing 0)⁻¹ * ‖(B ν (x + unit S.size κ) - B ν x : Mat)‖ := by
      have := D0_trivial_apply (S.spacing 0 : ℂ) (B ν) κ x
      unfold D0 at this
      rw [this, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
    rw [e, hLj]
    calc _ = ((S.L : ℝ) ^ j) ^ 2 * (S.spacing 0 * ‖(B ν (x + unit S.size κ) - B ν x : Mat)‖) := by field_simp
      _ ≤ _ := (le_div_iff₀' (by positivity)).1 (h2 κ ν x hx)

/-- **The size of a pair in the linear gauge.** The numbers `r`, `m`, `τ`, `e` are those of the bounds of the field, and `k`, `k₁`, `p`, `γ` those of the second entry. -/
theorem isNearSize_gaugedPair [NeZero N] (hG : G.LieInput) {x₀ : Site S.size} {D : ℕ} {r m τ e k k₁ p γ β : ℝ} {C : Fin 4 → Mat} {A : Form1 N S.size} {J : bondsIn X → Mat} {F : SecondEntryForms N S.size}
    (hD : 4 * (D + 1) < S.size) (hDr : (D : ℝ) ≤ r * S.L ^ j) (hX : ∀ x ∈ X, d1 x₀ x ≤ D) (hCC : ∀ ν, C ν ∈ G.lieC) (hAC : ∀ ν x, d1 x₀ x ≤ D → A ν x ∈ G.lieC) (hm0 : 0 ≤ m) (hC : ∀ ν, S.spacing 0 * ‖C ν‖ ≤ m / S.L ^ j)
    (hA : ∀ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖(A ν x - C ν : Mat)‖ ≤ τ / S.L ^ j) (he : ∀ κ ν x, d1 x₀ x ≤ D → d1 x₀ (x + unit S.size κ) ≤ D → S.spacing 0 * ‖(A ν (x + unit S.size κ) - A ν x : Mat)‖ ≤ e / ((S.L : ℝ) ^ j) ^ 2)
    (hrm : r * m ≤ 1 / 512) (hm : m ≤ 1 / 512) (hτ : τ ≤ 1 / 512) (hF : F.IsFormOf G (S.spacing 0 : ℂ) 1 X J) (hJ : ∀ b, J b ∈ G.lieC) {cK : Fin 4 → Fin 4 → Mat} {cψ : Mat} (hcK : ∀ μ ν, cK μ ν ∈ G.lieC) (hcK' : ∀ μ ν, cK ν μ = -cK μ ν) (hcψ : cψ ∈ G.lieC)
    (hβ : β ≤ 1) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁) (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ k) (hψ : ∀ x ∈ X, S.spacing j ^ 2 * ‖F.ψ x‖ ≤ k)
    (hK₁ : ∀ x x' μ ν, plaqCorners x μ ν ⊆ X → plaqCorners x' μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x' - F.K μ ν x‖ ≤ k₁ * ((d1 x x' : ℝ) / S.L ^ j) ^ β)
    (hψ₁ : ∀ x ∈ X, ∀ x' ∈ X, S.spacing j ^ 2 * ‖F.ψ x' - F.ψ x‖ ≤ k₁ * ((d1 x x' : ℝ) / S.L ^ j) ^ β)
    (hKc : ∀ x μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖AdE (linExp (S.spacing 0) C (crdAt x₀) x) (F.K μ ν x) - cK μ ν‖ ≤ γ) (hψc : ∀ x ∈ X, S.spacing j ^ 2 * ‖AdE (linExp (S.spacing 0) C (crdAt x₀) x) (F.ψ x) - cψ‖ ≤ γ)
    (hp : ∀ b ∈ innerBondsIn X, S.spacing j ^ 3 * ‖F.p b.1 b.2‖ ≤ p) (hγ₁ : 2 * k₁ + 8 * m * k ≤ γ) (hγ₂ : 2 * p + 40 * m * k ≤ γ)
    (hρ₁ : 2 ^ 12 * (r * m) * m + 2 ^ 5 * τ ≤ ρ) (hρ₂ : 2 ^ 13 * m * (m + τ) + 2 ^ 5 * e ≤ ρ) (hρ₃ : γ ≤ ρ) :
    IsNearSize G S X j β ρ (gaugedPair (S.spacing 0) C x₀ A X J) ∧ HasDivergenceSize G S 1 X j β γ fun b ↦ (gaugedPair (S.spacing 0) C x₀ A X J).2 b.1.1 b.1.2 := by
  have h0 := S.spacing_pos 0
  have hs : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hs0 : (0 : ℝ) < (S.L : ℝ) ^ j := one_pos.trans_le hs
  have hD2 : 2 * (D + 1) < S.size := by omega
  have hy : ∀ x ∈ X, ‖linExp (S.spacing 0) C (crdAt x₀) x‖ ≤ 1 / 512 := fun x hx ↦ (norm_linExp_crdAt_le h0 hs0 hD2 hDr hC (hX x hx)).trans hrm
  have hyC : ∀ x, linExp (S.spacing 0) C (crdAt x₀) x ∈ G.lieC := linExp_crdAt_mem hG hCC
  have hC' : ∀ ν, S.spacing 0 * ‖C ν‖ ≤ 1 / 128 := fun ν ↦ (hC ν).trans ((div_le_self hm0 hs).trans (hm.trans (by norm_num)))
  have hA' : ∀ ν x, d1 x₀ x ≤ D → S.spacing 0 * ‖(A ν x - C ν : Mat)‖ ≤ 1 / 128 := fun ν x hx ↦ by
    have h1 := hA ν x hx
    have h2 : 0 ≤ τ := by simpa using (le_div_iff₀ hs0).1 ((mul_nonneg h0.le (norm_nonneg _)).trans h1)
    exact h1.trans ((div_le_self h2 hs).trans (hτ.trans (by norm_num)))
  have hin : ∀ {ν x}, (ν, x) ∈ bondsIn X → (gaugedPair (S.spacing 0) C x₀ A X J).1 ν x = gaugedAt (S.spacing 0) C x₀ A ν x := fun h ↦ ite_eq_left h
  have hent : HasDivergenceSize G S 1 X j β γ fun b ↦ (gaugedPair (S.spacing 0) C x₀ A X J).2 b.1.1 b.1.2 := by
    have h := hasDivergenceSize_slowGauge hG hF hyC (fun x hx ↦ (hy x hx).trans (by norm_num)) hm0 (fun x hx x' hx' ↦ norm_linExp_crdAt_sub_le h0 (by omega) hC (hX x hx) (hX x' hx')) hcK hcK' hcψ hβ hk hk₁ hK hψ hK₁ hψ₁ hKc hψc hp hγ₁ hγ₂
    have e : (fun b : bondsIn X ↦ (gaugedPair (S.spacing 0) C x₀ A X J).2 b.1.1 b.1.2) = fun b ↦ Ad (expU (Complex.I • linExp (S.spacing 0) C (crdAt x₀) b.1.2)) (J b) := funext fun b ↦ gaugedPair_snd_apply J b
    rwa [e]
  refine ⟨⟨fun ν x ↦ ?_, fun ν x ↦ ?_, isFieldOfSize_one_of_lattice (fun b hb ↦ ?_) fun κ ν x hx ↦ ?_, hent.mono_const hρ₃⟩, hent⟩
  · by_cases h : (ν, x) ∈ bondsIn X
    · rw [hin h]
      have hx := hX x (mem_bondsIn.1 h).1
      exact gaugedAt_mem_lieC h0 hG hCC (hAC ν x hx) ((hy x (mem_bondsIn.1 h).1).trans (by norm_num)) (hC' ν) (hA' ν x hx)
    · have e : (gaugedPair (S.spacing 0) C x₀ A X J).1 ν x = 0 := ite_eq_right h
      rw [e]
      exact (G.lieCSubmodule hG).zero_mem
  · by_cases h : (ν, x) ∈ bondsIn X
    · rw [gaugedPair_snd_apply J ⟨(ν, x), h⟩]
      exact Ad_mem_lieC hG (expU_mem_complexified hG (hyC _)) (hJ _)
    · have e : (gaugedPair (S.spacing 0) C x₀ A X J).2 ν x = 0 := Form1.ofBondsIn_of_notMem (fun b : bondsIn X ↦ Ad (expU (Complex.I • linExp (S.spacing 0) C (crdAt x₀) b.1.2)) (J b)) h
      rw [e]
      exact (G.lieCSubmodule hG).zero_mem
  · rw [hin hb]
    exact (norm_gaugedAt_le h0 hs hD2 hDr hC hA hrm hm hτ b.1 (hX _ (mem_bondsIn.1 hb).1)).trans (div_le_div_of_nonneg_right hρ₁ hs0.le)
  · obtain ⟨p1, p2, p3, p4⟩ := plaqCorners_subset_iff.1 hx
    rw [hin (mem_bondsIn.2 ⟨p2, p4⟩), hin (mem_bondsIn.2 ⟨p1, p3⟩)]
    exact (norm_gaugedAt_step_le h0 hs hD2 hDr hC hA hrm hm hτ he κ ν (hX _ p1) (hX _ p2)).trans (div_le_div_of_nonneg_right hρ₂ (by positivity))

end Scale

end CoreLean.WilsonLoop

end
