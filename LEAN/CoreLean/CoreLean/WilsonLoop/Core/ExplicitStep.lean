module

public import CoreLean.BGA2
public import CoreLean.WilsonLoop.Core.ExplicitConditions

/-!
# The explicit conditions for the pairs of a step

`prop:membership-step` (Core, `BALABAN_CORE.tex`): the moved pair over the restriction to `X` of a pair which satisfies the explicit
conditions for scale `n + 1` on `Y ⊃ X` with the factors `c⁺`, with fields whose five numbers at scale `n` are at most `cρ_{0,n}`,
satisfies the explicit conditions for scale `j ≤ n` on `X` with the factors `θc_{j,i}` (`explicitConditions_step`).

At a site `x` of the layer `i` of `X`, which lies in a layer `m ≥ i` of `Y`, the quantities of the pair in the unit `a_i` are at most
`c⁺_{n+1,i}r_i` if `m = i` and `r_i/16` if `m > i`; the move changes them by at most `¼θβ2^{-(n-i)}r_i` (`MoveExcess` on the ball of the
radius `3a_i` about `x`); and the sum is at most `θc_{j,i}r_i` (`layer_sum_le`).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

/-! ### Units -/

section Units

variable {S : SeqDom}

/-- **The quantity of a pair at a site and the change by the move.** -/
theorem layer_quantity_le (hL : 28 ≤ S.L) {θ β : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4) {i j n m : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) {k : ℕ} (hk : 1 ≤ k) {T e : ℝ}
    (hT0 : 0 ≤ T) (hT : sp S.L S.k m ^ k * T ≤ layerFactorPlus θ β (n + 1) m * r m)
    {b : ℝ} (he : e ≤ (θ * β / 4 - b) * 2⁻¹ ^ (n - i) * r i) :
    sp S.L S.k i ^ k * T + e ≤ (θ * layerFactor β j i - b * 2⁻¹ ^ (n - i)) * r i := by
  obtain ⟨h1, h2⟩ := layer_sum_le hθ hθ1 hβ0 hβ hij hjn
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  rcases him.eq_or_lt with rfl | hlt
  · have h3 := mul_le_mul_of_nonneg_right h1 (hr i)
    linarith only [h3, hT, he]
  · obtain ⟨s, hs⟩ : ∃ s, m = i + (s + 1) := ⟨m - i - 1, by omega⟩
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    have hq0 : (0 : ℝ) < S.L ^ (s + 1) := by positivity
    have esp : sp S.L S.k m = sp S.L S.k i * (S.L : ℝ) ^ (s + 1) := by
      rw [hs]; simp only [sp]; rw [pow_add]; ring
    have h4 : (S.L : ℝ) ^ (s + 1) ≤ ((S.L : ℝ) ^ (s + 1)) ^ k := le_self_pow₀ (one_le_pow₀ (by linarith only [hL'])) (by omega)
    have h5 : (S.L : ℝ) ^ (s + 1) * (sp S.L S.k i ^ k * T) ≤ r m := by
      calc (S.L : ℝ) ^ (s + 1) * (sp S.L S.k i ^ k * T) ≤ ((S.L : ℝ) ^ (s + 1)) ^ k * (sp S.L S.k i ^ k * T) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = sp S.L S.k m ^ k * T := by rw [esp, mul_pow]; ring
        _ ≤ layerFactorPlus θ β (n + 1) m * r m := hT
        _ ≤ r m := mul_le_of_le_one_left (hr m) (layerFactorPlus_le_one (by linarith only [hθ]) hθ1 hβ0 (by linarith only [hβ]) _ _)
    have h6 := hgr i m hlt
    rw [show m - i = s + 1 by omega] at h6
    have h7 : (12 : ℝ) * 2 ^ (s + 1) ≤ S.L ^ (s + 1) := by
      have a1 : (14 : ℝ) ^ (s + 1) * 2 ^ (s + 1) ≤ S.L ^ (s + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
      have a2 : (12 : ℝ) ≤ 14 ^ (s + 1) := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 14) (by omega))
      exact (mul_le_mul_of_nonneg_right a2 (by positivity)).trans a1
    have h8 : (S.L : ℝ) ^ (s + 1) * (sp S.L S.k i ^ k * T) ≤ S.L ^ (s + 1) * (1 / 16 * r i) := by
      have a3 := mul_le_mul_of_nonneg_right h7 (hr i)
      linarith only [h5, h6, a3]
    have h9 := le_of_mul_le_mul_left h8 hq0
    have h10 := mul_le_mul_of_nonneg_right h2 (hr i)
    linarith only [h9, h10, he]

/-- The number of the move in the unit `a_i`. -/
theorem moveRadius_le (hL : 28 ≤ S.L) {i n : ℕ} (hin : i ≤ n) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hgr : RadiusGrowth ρ) {c : ℝ} (hc : 0 ≤ c) :
    sp S.L S.k i / sp S.L S.k n * (c * ρ n) ≤ c * 2⁻¹ ^ (n - i) * ρ i := by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  rcases hin.eq_or_lt with rfl | hlt
  · rw [div_self hsi.ne', Nat.sub_self, pow_zero, one_mul, mul_one]
  · obtain ⟨s, hs⟩ : ∃ s, n - i = s := ⟨_, rfl⟩
    have h6 := hgr i n hlt
    rw [hs] at h6 ⊢
    have esp : sp S.L S.k n = sp S.L S.k i * (S.L : ℝ) ^ s := by
      rw [show n = i + s by omega]; simp only [sp]; rw [pow_add]; ring
    have hLs : (0 : ℝ) < (S.L : ℝ) ^ s := by positivity
    have e1 : sp S.L S.k i / sp S.L S.k n = ((S.L : ℝ) ^ s)⁻¹ := by rw [esp]; field_simp
    have h7 : ((S.L : ℝ) ^ s)⁻¹ * (3 / 4 * 2 ^ s) ≤ 2⁻¹ ^ s := by
      rw [inv_mul_le_iff₀ hLs, ← mul_pow]
      have : (2 : ℝ) ^ s ≤ (S.L * 2⁻¹ : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
      have h0 : (0 : ℝ) ≤ 2 ^ s := by positivity
      linarith only [this, h0]
    rw [e1]
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hc) (inv_pos.2 hLs).le
    have h9 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hc (hρ i))
    linarith only [h8, h9]

end Units

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Step

variable {S : SeqDom} [NeZero N]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The bounds of a field restrict to a smaller set. -/
theorem FieldBounds.restrict_set {X Y : Set Torus} (hXY : X ⊆ Y) {i : ℕ} {U : Cfg} {βd h : ℝ} (hβ : 0 ≤ βd) {H : Forms}
    (hH : FieldBounds S Y i U βd h H) : FieldBounds S X i U βd h H where
  sup := (mul_le_mul_of_nonneg_left (sup1On_restrict S hXY fun _ _ _ => rfl) (Lattices.sp_pos S.Lpos i).le).trans hH.sup
  grad := (mul_le_mul_of_nonneg_left (supGradOn_restrict S hXY (fun _ _ _ => rfl) fun _ _ _ => rfl) (sq_nonneg _)).trans hH.grad
  holder := (mul_le_mul_of_nonneg_left (holderNormOn_mono S.Lpos le_rfl hβ fun _ _ _ _ hb _ _ _ => ⟨hb.trans hXY, rfl⟩)
    (sq_nonneg _)).trans hH.holder

/-- The pair is small in the unit `a_i` on the ball of the radius `3a_i` about a site of `Ω_i`. -/
theorem ExplicitConditions.smallPairOn {βd : ℝ} {Ω : ℕ → Set Torus} (h0 : Ω 0 = Set.univ) {J' : ℕ} {Y : Set Torus} {d ρ₀ ρ₁ : ℕ → ℝ}
    {CJ : ℝ} {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms} (hq : ExplicitConditions S G βd Ω J' Y d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hd : ∀ i, d i ≤ 1) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) {σ : ℝ} (hσ : ∀ i, (S.L : ℝ) ^ 2 * (ρ₀ i + ρ₁ i) ≤ σ) {i : ℕ}
    (hiJ : i ≤ J' + 1) {X : Set Torus} (hXY : X ⊆ Y) (hXΩ : ∀ y ∈ X, ∀ l, l + 1 = i → y ∈ Ω l) : SmallPairOn S G X i σ σ Ub U A' := by
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hfin : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  have hσ0 : 0 ≤ σ := (mul_nonneg (by positivity) (add_nonneg (hρ₀ 0) (hρ₁ 0))).trans (hσ 0)
  have hlay : ∀ y ∈ fineSet S X, ∃ m, InLayer S Ω J' m y ∧ sp S.L S.k i ≤ S.L * sp S.L S.k m := fun y hy => by
    obtain ⟨m, hm, hmax⟩ := exists_inLayer h0 J' y
    refine ⟨m, hm, ?_⟩
    have him : i ≤ m + 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      · have := hmax (i - 1) (by omega) (hXΩ _ hy (i - 1) (by omega))
        omega
    calc sp S.L S.k i ≤ sp S.L S.k (m + 1) := by
          unfold sp; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 him) (eta_pos S.Lpos).le
      _ = S.L * sp S.L S.k m := by unfold sp; rw [pow_succ]; ring
  have hρ₀σ : ∀ m, (S.L : ℝ) ^ 2 * ρ₀ m ≤ σ := fun m =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hρ₁ m)) (by positivity)).trans (hσ m)
  have hρ₁σ : ∀ m, (S.L : ℝ) ^ 2 * ρ₁ m ≤ σ := fun m =>
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hρ₀ m)) (by positivity)).trans (hσ m)
  have hpl : ∀ (h : ℝ) m, sp S.L S.k i ≤ S.L * sp S.L S.k m → h ≤ d m * ρ₀ m * (a0 S / sp S.L S.k m) ^ 2 →
      h ≤ σ * (a0 S / sp S.L S.k i) ^ 2 := fun h m hm hh => by
    have hsm := Lattices.sp_pos (k := S.k) S.Lpos m
    have h1 : a0 S / sp S.L S.k m ≤ S.L * (a0 S / sp S.L S.k i) := by
      rw [mul_div_assoc', div_le_div_iff₀ hsm hsi]
      have := mul_le_mul_of_nonneg_left hm ha.le
      linarith only [this]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc h ≤ d m * ρ₀ m * (a0 S / sp S.L S.k m) ^ 2 := hh
      _ ≤ ρ₀ m * (a0 S / sp S.L S.k m) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hρ₀ m) (hd m)) (sq_nonneg _)
      _ ≤ ρ₀ m * (S.L * (a0 S / sp S.L S.k i)) ^ 2 := mul_le_mul_of_nonneg_left h2 (hρ₀ m)
      _ = S.L ^ 2 * ρ₀ m * (a0 S / sp S.L S.k i) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hρ₀σ m) (sq_nonneg _)
  refine ⟨fun μ x hx => hq.rep μ x ⟨hfin hx.1, hfin hx.2⟩, hq.real_mem, fun μ x hx => hq.form_mem μ x ⟨hfin hx.1, hfin hx.2⟩,
    fun μ ν x hne hP => ?_, fun μ ν x hne hP => ?_, ?_, ?_⟩
  · obtain ⟨m, hm, h1⟩ := hlay x hP.1
    exact hpl _ m h1 (hq.plaq_real m x hm μ ν hne (plaqIn_mono S hfin hP))
  · obtain ⟨m, hm, h1⟩ := hlay x hP.1
    exact hpl _ m h1 (hq.plaq_pair m x hm μ ν hne (plaqIn_mono S hfin hP))
  · rw [mul_comm, ← le_div_iff₀ hsi]
    refine (supOn_le_iff (by positivity)).2 fun b hb => ?_
    obtain ⟨m, hm, h1⟩ := hlay b.2 hb.1
    rw [le_div_iff₀ hsi, mul_comm]
    have h2 := (hq.form_sup m b.2 hm b.1 ⟨hfin hb.1, hfin hb.2⟩).trans (mul_le_of_le_one_left (hρ₁ m) (hd m))
    have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (A' b.1 b.2))
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ S.L)
    have h5 : (S.L : ℝ) * ρ₁ m ≤ S.L ^ 2 * ρ₁ m := mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by norm_num)) (hρ₁ m)
    linarith only [h3, h4, h5, hρ₁σ m]
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    refine (supOn_le_iff (by positivity)).2 fun b hb => ?_
    obtain ⟨m, hm, h1⟩ := hlay b.2.2 hb.1
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h2 := (hq.form_grad m b.2.2 hm b.1 b.2.1 (plaqIn_mono S hfin hb)).trans (mul_le_of_le_one_left (hρ₁ m) (hd m))
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsi.le h1 2)
      (norm_nonneg (Transports.gradU (aC S) U A' (b.1, b.2.1) b.2.2))
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
    rw [mul_pow] at h3
    linarith only [h3, h4, hρ₁σ m]

/-- **`prop:membership-step`**: the explicit conditions (E1), (E3), (E4) for the moved pair. The gauge field is not changed, so that (E2)
for scale `j` and `X` is the condition (E2) of the hypothesis. The number `b` is the room which the move leaves: the factors are
`θc_{j,i} - b2^{-(n-i)}`, and the proposition is the case `b = 0`. -/
theorem explicitConditions_step (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (Q : PairSetting hG S) (hL : 28 ≤ S.L)
    (hM : 1 ≤ S.mM) {n j : ℕ} (hn : n ≤ S.k) (hjn : j ≤ n) {ΩY ΩX : ℕ → Set Torus} (hY0 : ΩY 0 = Set.univ)
    (hX0 : ΩX 0 = Set.univ) (hsep : ∀ i < n, ∀ y ∈ ΩY (i + 1), ∀ z, dist y z ≤ 3 * sp S.L S.k (i + 1) → z ∈ ΩY i)
    (hsub : ∀ i ≤ j, ΩX i ⊆ ΩY i) {X Y : Set Torus} (hXY : X ⊆ Y) {θ β : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 4) {ρ₀ ρ₁ : ℕ → ℝ} (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀) (hgr₁ : RadiusGrowth ρ₁)
    {CJ Cα c b : ℝ} (hb0 : 0 ≤ b) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hc0 : 0 ≤ c) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i)
    (hc : (13 + 3 * (1024 * N)) * CJ * Cα * c ≤ θ * β / 4 - b)
    (hsmall : ∀ i, (S.L : ℝ) ^ 2 * (ρ₀ i + ρ₁ i) ≤ 1 / (512 * Real.sqrt N)) {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G Q.βd ΩY (n + 1) Y (layerFactorPlus θ β (n + 1)) ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    {A : Forms} (hAl : ∀ μ x, A μ x ∈ G.lieC) (hA : FieldBounds S X n U Q.βd (c * ρ₀ n) A) {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hψl : ∀ x, ψ' x ∈ G.lieC) (hψ1 : sp S.L S.k n ^ 2 * sup0On S X ψ' ≤ c * ρ₀ n)
    (hψ2 : sp S.L S.k n ^ 2 * holder0On S X n U Q.βd ψ' ≤ c * ρ₀ n) :
    ExplicitConditions S G Q.βd ΩX j X (fun i => θ * layerFactor β j i - b * 2⁻¹ ^ (n - i)) ρ₀ ρ₁ CJ (move Ub A (a0 S)) (movedSecond S hG Ub J A ψ') U
      (movedForm S A A') (K + D1 (aC S) Ub A) (ψ + ψ') (pMoved S hG Ub U p A ψ') := by
  have ha := a0_pos S
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hfin : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsqrt : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1
  set σ : ℝ := 1 / (512 * Real.sqrt N) with hσ
  have hσs : Real.sqrt N * σ = 1 / 512 := by rw [hσ]; field_simp
  have hσ0 : 0 < σ := by positivity
  have hσ1 : 512 * σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hsqrt hσ0.le
    linarith only [this, hσs]
  set C₂ : ℝ := 13 + 3 * (1024 * N) with hC₂
  have hC₂13 : 13 ≤ C₂ := by rw [hC₂]; linarith only [hN1]
  have hθβ : θ * β ≤ 1 / 4 := by
    have := mul_le_mul hθ1 hβ hβ0 (by norm_num); linarith only [this]
  -- the constants
  have hk1 : C₂ * c ≤ C₂ * CJ * Cα * c := by
    have h1 : (1 : ℝ) ≤ CJ * Cα := one_le_mul_of_one_le_of_one_le hCJ hCα
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith only [hC₂13]) hc0 : 0 ≤ C₂ * c)
    linarith only [h2]
  have hkJ : C₂ * c * CJ ≤ C₂ * CJ * Cα * c := by
    have h2 := mul_le_mul_of_nonneg_left hCα (mul_nonneg (mul_nonneg (by linarith only [hC₂13]) hc0) (by linarith only [hCJ]) : 0 ≤ C₂ * c * CJ)
    linarith only [h2]
  have hkα : C₂ * c * Cα ≤ C₂ * CJ * Cα * c := by
    have h2 := mul_le_mul_of_nonneg_left hCJ (mul_nonneg (mul_nonneg (by linarith only [hC₂13]) hc0) (by linarith only [hCα]) : 0 ≤ C₂ * c * Cα)
    linarith only [h2]
  have hc1 : c ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC₂13 hc0
    linarith only [this, hk1, hc, hθβ, hc0, hb0]
  have hJ0 : 0 < CJ := by linarith only [hCJ]
  -- the radius of the move in the unit `a_i`
  let r : ℕ → ℝ := fun i => sp S.L S.k i / sp S.L S.k n * (c * ρ₀ n)
  have hr0 : ∀ i, 0 ≤ r i := fun i => mul_nonneg (div_pos (Lattices.sp_pos S.Lpos i) (Lattices.sp_pos S.Lpos n)).le (mul_nonneg hc0 (hρ₀ n))
  have hr1 : ∀ i ≤ n, r i ≤ c * ρ₀ n := fun i hi => by
    refine mul_le_of_le_one_left (mul_nonneg hc0 (hρ₀ n)) ((div_le_one (Lattices.sp_pos S.Lpos n)).2 ?_)
    unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL']) hi) (eta_pos S.Lpos).le
  have hrσ : ∀ i ≤ n, r i ≤ σ := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_right hc1 (hρ₀ n)
    have h2 : ρ₀ n ≤ S.L ^ 2 * (ρ₀ n + ρ₁ n) :=
      (le_add_of_nonneg_right (hρ₁ n)).trans (le_mul_of_one_le_left (add_nonneg (hρ₀ n) (hρ₁ n)) (one_le_pow₀ (by linarith only [hL'])))
    linarith only [hr1 i hi, h1, h2, hsmall n]
  have hp2 : ∀ i, (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := fun i => by positivity
  have hrr : ∀ i ≤ n, C₂ * r i ≤ C₂ * c * (2⁻¹ ^ (n - i) * ρ₀ i) := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_left (moveRadius_le hL hi hρ₀ hgr₀ hc0) (by linarith only [hC₂13] : 0 ≤ C₂)
    linarith only [h1]
  have he₀ : ∀ i ≤ n, C₂ * r i ≤ (θ * β / 4 - b) * 2⁻¹ ^ (n - i) * ρ₀ i := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_right (hk1.trans hc) (mul_nonneg (hp2 i) (hρ₀ i))
    linarith only [hrr i hi, h1]
  have heJ : ∀ i ≤ n, C₂ * r i ≤ (θ * β / 4 - b) * 2⁻¹ ^ (n - i) * (ρ₀ i / CJ) := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_right (hkJ.trans hc) (mul_nonneg (hp2 i) (div_nonneg (hρ₀ i) hJ0.le))
    have e : C₂ * c * CJ * (2⁻¹ ^ (n - i) * (ρ₀ i / CJ)) = C₂ * c * (2⁻¹ ^ (n - i) * ρ₀ i) := by field_simp
    rw [e] at h1
    linarith only [hrr i hi, h1]
  have he₁ : ∀ i ≤ n, C₂ * r i ≤ (θ * β / 4 - b) * 2⁻¹ ^ (n - i) * ρ₁ i := fun i hi => by
    have h1 := mul_le_mul_of_nonneg_right (hkα.trans hc) (mul_nonneg (hp2 i) (hρ₁ i))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hα i) (hp2 i)) (mul_nonneg (by linarith only [hC₂13]) hc0 : 0 ≤ C₂ * c)
    linarith only [hrr i hi, h1, h2]
  -- the move at a site
  have hloc : ∀ i x, InLayer S ΩX j i x → ∃ m, InLayer S ΩY (n + 1) m x ∧ i ≤ m ∧ ∃ X' ⊆ X,
      (∀ z ∈ X, dist (S.ef x) z ≤ 3 * sp S.L S.k i → z ∈ X') ∧ MoveExcess S hG Q.βd X' i Ub U A' A ψ' (r i) := fun i x hx => by
    have hin : i ≤ n := hx.le.trans hjn
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    obtain ⟨m, hm, hmax⟩ := exists_inLayer hY0 (n + 1) x
    refine ⟨m, hm, hmax i (by omega) (hsub i hx.le hx.mem), X ∩ {z | dist (S.ef x) z ≤ 3 * sp S.L S.k i}, inter_subset_left,
      fun z hz hd => ⟨hz, hd⟩, ?_⟩
    have hsp : SmallPairOn S G (X ∩ {z | dist (S.ef x) z ≤ 3 * sp S.L S.k i}) i σ σ Ub U A' :=
      hq.smallPairOn hY0 (layerFactorPlus_le_one (by linarith only [hθ]) hθ1 hβ0 (by linarith only [hβ]) (n + 1)) hρ₀ hρ₁ hsmall
        (by omega) (inter_subset_left.trans hXY) fun y hy l hl => by
          subst hl
          exact hsep l (by omega) _ (hsub _ hx.le hx.mem) y hy.2
    have hAX : FieldBounds S (X ∩ {z | dist (S.ef x) z ≤ 3 * sp S.L S.k i}) i U Q.βd (r i) A :=
      FieldBounds.restrict_set inter_subset_left Q.βd_pos.le (hA.scale hin Q.βd_pos.le)
    have hbig : 4 * (S.L ^ i + 2) < SequenceAverages.N0 S := by
      have h1 : S.L ^ i ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos (by omega)
      have h2 : S.L ≤ S.L ^ S.mT := Nat.le_self_pow (by have := S.one_le_mT; omega) _
      have h3 : SequenceAverages.N0 S = 2 * (S.L ^ S.mT * S.L ^ S.k) := by rw [SequenceAverages.N0_eq S, pow_add]
      have h4 : 28 * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ (hL.trans h2)
      have h5 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
      omega
    refine moveExcess_of_small hG hComplex Q (by omega) (not_pairBox_ball S hL hM (by omega) (c := S.ef x) fun z
      (hz : z ∈ X ∩ {z | dist (S.ef x) z ≤ 3 * sp S.L S.k i}) => (dist_comm _ _).trans_le hz.2) hbig hsp hσ0.le hσs.le hσ1 hAl ?_ hAX ?_
    · have h1 := mul_le_mul_of_nonneg_left (hrσ i hin) (Real.sqrt_nonneg (N : ℝ))
      linarith only [h1, hσs]
    · have h1 : sup0On S (X ∩ {z | dist (S.ef x) z ≤ 3 * sp S.L S.k i}) ψ' ≤ sup0On S X ψ' :=
        supOn_mono (fun _ => norm_nonneg _) fun y hy => hy.1
      have h2 := scaled_le 2 hsi (Lattices.sp_pos (k := S.k) S.Lpos n) (supOn_nonneg fun _ => norm_nonneg _) h1 hψ1
      have h3 : sp S.L S.k i / sp S.L S.k n ≤ 1 := by
        rw [div_le_one (Lattices.sp_pos S.Lpos n)]
        unfold sp
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL']) hin) (eta_pos S.Lpos).le
      exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one (div_pos hsi (Lattices.sp_pos S.Lpos n)).le h3 (by norm_num)) (mul_nonneg hc0 (hρ₀ n)))
  -- the sites next to `x`
  have ha0 : ∀ i, a0 S ≤ sp S.L S.k i := fun i => by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL']) (Nat.zero_le i)) (eta_pos S.Lpos).le
  have hplX : ∀ {i : ℕ} {x : Fine} {X' : Set Torus}, (∀ z ∈ X, dist (S.ef x) z ≤ 3 * sp S.L S.k i → z ∈ X') → ∀ {μ ν : Fin 4},
      PlaqIn (fineSet S X) μ ν x → PlaqIn (fineSet S X') μ ν x := fun {i x X'} hb {μ ν} hP => by
    have h1 := ha0 i
    have hd : ∀ y, dist (S.ef y) (S.ef x) ≤ 2 * a0 S → y ∈ fineSet S X → y ∈ fineSet S X' := fun y hy hyX =>
      hb _ hyX (by rw [dist_comm]; linarith only [hy, h1, ha])
    exact ⟨hd _ (by rw [dist_self]; linarith only [ha]) hP.1, hd _ (by linarith only [WalkFamilies.dist_ef_add_unit x μ, ha]) hP.2.1,
      hd _ (by linarith only [WalkFamilies.dist_ef_add_unit x ν, ha]) hP.2.2.1, hd _ (WalkFamilies.dist_ef_add_two S x μ ν) hP.2.2.2⟩
  have hinX : ∀ {i : ℕ} {x : Fine} {X' : Set Torus}, (∀ z ∈ X, dist (S.ef x) z ≤ 3 * sp S.L S.k i → z ∈ X') → ∀ {μ : Fin 4},
      IsInteriorBond S (fineSet S X) μ x → IsInteriorBond S (fineSet S X') μ x := fun {i x X'} hb {μ} hI => by
    have h1 := ha0 i
    have hd : ∀ y, dist (S.ef y) (S.ef x) ≤ 3 * a0 S → y ∈ fineSet S X → y ∈ fineSet S X' := fun y hy hyX =>
      hb _ hyX (by rw [dist_comm]; linarith only [hy, h1, ha])
    have hm : ∀ ν, dist (S.ef (x - unit _ ν)) (S.ef x) ≤ a0 S := fun ν => by
      have := WalkFamilies.dist_ef_add_unit (x - unit _ ν) ν
      rwa [sub_add_cancel, dist_comm] at this
    refine ⟨⟨hd _ (by rw [dist_self]; linarith only [ha]) hI.1.1, hd _ (by linarith only [WalkFamilies.dist_ef_add_unit x μ, ha]) hI.1.2⟩,
      fun ν hν => ⟨hplX hb (hI.2 ν hν).1, ?_⟩⟩
    obtain ⟨b1, b2, b3, b4⟩ := (hI.2 ν hν).2
    exact ⟨hd _ (by linarith only [hm ν, ha]) b1,
      hd _ (by linarith only [dist_triangle (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x - unit _ ν)) (S.ef x), hm ν,
        WalkFamilies.dist_ef_add_unit (x - unit _ ν) μ, ha]) b2,
      hd _ (by linarith only [dist_triangle (S.ef (x - unit _ ν + unit _ ν)) (S.ef (x - unit _ ν)) (S.ef x), hm ν,
        WalkFamilies.dist_ef_add_unit (x - unit _ ν) ν, ha]) b3,
      hd _ (by linarith only [dist_triangle (S.ef (x - unit _ ν + unit _ μ + unit _ ν)) (S.ef (x - unit _ ν)) (S.ef x), hm ν,
        WalkFamilies.dist_ef_add_two S (x - unit _ ν) μ ν, ha]) b4⟩
  have hconv : ∀ {s h D : ℝ}, 0 < s → (h ≤ D * (a0 S / s) ^ 2 ↔ s ^ 2 * (h / a0 S ^ 2) ≤ D) := fun {s h D} hs => by
    rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm h]
  have hquant := fun {i m : ℕ} (hij : i ≤ j) (him : i ≤ m) {r : ℕ → ℝ} => layer_quantity_le (S := S) (n := n) (r := r) hL hθ hθ1 hβ0 hβ hij hjn him
  have hρJ : ∀ i, 0 ≤ ρ₀ i / CJ := fun i => div_nonneg (hρ₀ i) hJ0.le
  have hgrJ : RadiusGrowth fun i => ρ₀ i / CJ := fun i g hig => by
    have h1 := div_le_div_of_nonneg_right (hgr₀ i g hig) hJ0.le
    exact h1.trans_eq (mul_div_assoc _ _ _)
  -- the weights of the Hölder numbers and the change of the unit from `a_n` to `a_i`
  have hrp : ∀ {x x' : Fine}, x ≠ x' → ∀ {i m : ℕ}, i ≤ m → ∀ t : ℝ, 0 ≤ t →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-Q.βd) * t ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m) ^ (-Q.βd) * t :=
    fun {x x'} hxx {i m} him t ht => by
      have hd : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hxx
      have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := by positivity
      have hLm : (0 : ℝ) < (S.L : ℝ) ^ m := by positivity
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (div_pos hd hLm)
        (div_le_div_of_nonneg_left hd.le hLi (pow_le_pow_right₀ (by linarith only [hL']) him)) (neg_nonpos.2 Q.βd_pos.le)) ht
  have hscale : ∀ {i : ℕ}, i ≤ n → ∀ {T : ℝ}, 0 ≤ T → sp S.L S.k n ^ 2 * T ≤ c * ρ₀ n → sp S.L S.k i ^ 2 * T ≤ r i :=
    fun {i} hi {T} hT h => by
      have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
      have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
      have h2 := scaled_le 2 hsi hsn hT le_rfl h
      have h3 : sp S.L S.k i / sp S.L S.k n ≤ 1 := by
        rw [div_le_one hsn]
        unfold sp
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL']) hi) (eta_pos S.Lpos).le
      exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one (div_pos hsi hsn).le h3 (by norm_num)) (mul_nonneg hc0 (hρ₀ n)))
  have hmov : ∀ μ x, move Ub A (a0 S) μ x ∈ G.complexified := fun μ x =>
    G.complexified.mul_mem (Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ (hAl μ x), rfl⟩) (hq.pair_mem μ x)
  have hK' : ∀ μ ν x, D1 (aC S) Ub A μ ν x ∈ G.lieC := D1_mem (aC S) hG hq.pair_mem hAl
  have hUr : ∀ μ x, U μ x ∈ G.complexified := fun μ x => hComplex (hq.real_mem μ x)
  refine
    { rep := fun μ x hx => ?_
      real_mem := hq.real_mem
      pair_mem := hmov
      form_mem := fun μ x hx => ?_
      plaq_real := fun i x hx μ ν hne hP => ?_
      plaq_pair := fun i x hx μ ν hne hP => ?_
      form_sup := fun i x hx μ hb => ?_
      form_grad := fun i x hx μ ν hP => ?_
      K_mem := fun μ ν x hne hP => (G.lieCSubmodule hG).add_mem (hq.K_mem μ ν x hne (plaqIn_mono S hfin hP)) (hK' μ ν x)
      ψ_mem := fun x hx => (G.lieCSubmodule hG).add_mem (hq.ψ_mem x (hfin hx)) (hψl x)
      p_mem := fun μ x hI => ?_
      K_skew := fun μ ν x hne hP => ?_
      second := fun μ x hI => ?_
      K_sup := fun i x hx μ ν hne hP => ?_
      K_holder := fun i x hx μ ν x' γ hne hbox hxx hd hγ => ?_
      ψ_sup := fun i x hx hxX => ?_
      ψ_holder := fun i x hx x' γ hbox hxx hd hγ => ?_
      p_sup := fun i x hx μ hI => ?_ }
  · obtain ⟨i, hi, -⟩ := exists_inLayer hX0 j x
    obtain ⟨m, -, -, X', -, hb, E⟩ := hloc i x hi
    have h1 := ha0 i
    exact E.rep μ x ⟨hb _ hx.1 (by rw [dist_self]; linarith only [h1, ha]),
      hb _ hx.2 (by rw [dist_comm]; linarith only [WalkFamilies.dist_ef_add_unit x μ, h1, ha])⟩
  · obtain ⟨i, hi, -⟩ := exists_inLayer hX0 j x
    obtain ⟨m, -, -, X', -, hb, E⟩ := hloc i x hi
    have h1 := ha0 i
    exact E.form_mem μ x ⟨hb _ hx.1 (by rw [dist_self]; linarith only [h1, ha]),
      hb _ hx.2 (by rw [dist_comm]; linarith only [WalkFamilies.dist_ef_add_unit x μ, h1, ha])⟩
  · -- the plaquettes of the gauge field
    obtain ⟨m, hm, him, -⟩ := hloc i x hx
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := (hconv (Lattices.sp_pos S.Lpos m)).1 (hq.plaq_real m x hm μ ν hne (plaqIn_mono S hfin hP))
    have h2 := hquant hx.le him hρ₀ hgr₀ (k := 2) (by norm_num) (div_nonneg (hs_nonneg _) (sq_nonneg _)) h1
      (e := 0) (mul_nonneg (mul_nonneg (le_trans (by positivity) hc) (hp2 i)) (hρ₀ i))
    rw [add_zero] at h2
    exact (hconv hsi).2 h2
  · -- the plaquettes of the pair
    obtain ⟨m, hm, him, X', -, hb, E⟩ := hloc i x hx
    have hin : i ≤ n := hx.le.trans hjn
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := (hconv (Lattices.sp_pos S.Lpos m)).1 (hq.plaq_pair m x hm μ ν hne (plaqIn_mono S hfin hP))
    have h2 := hquant hx.le him hρ₀ hgr₀ (k := 2) (by norm_num) (div_nonneg (hs_nonneg _) (sq_nonneg _)) h1 (he₀ i hin)
    have h3 := (hconv hsi).1 (E.plaq μ ν x hne (hplX hb hP))
    have h4 := hs_add_le ((plaq (move Ub A (a0 S)) μ ν x : Mat) - (plaq Ub μ ν x : Mat)) ((plaq Ub μ ν x : Mat) - 1)
    rw [sub_add_sub_cancel] at h4
    refine (hconv hsi).2 ?_
    have h5 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (sq_nonneg (a0 S))) (sq_nonneg (sp S.L S.k i))
    rw [add_div, mul_add] at h5
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    linarith only [h2, h3, h5, h6, hr0 i]
  · -- the values of the form
    obtain ⟨m, hm, him, X', -, hb', E⟩ := hloc i x hx
    have hin : i ≤ n := hx.le.trans hjn
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h0 := ha0 i
    have h1 := hq.form_sup m x hm μ ⟨hfin hb.1, hfin hb.2⟩
    have h2 := hquant hx.le him hρ₁ hgr₁ (k := 1) le_rfl (norm_nonneg (A' μ x)) (by rw [pow_one]; exact h1) (he₁ i hin)
    have h3 := E.form_sup μ x ⟨hb' _ hb.1 (by rw [dist_self]; linarith only [h0, ha]),
      hb' _ hb.2 (by rw [dist_comm]; linarith only [WalkFamilies.dist_ef_add_unit x μ, h0, ha])⟩
    have h4 := mul_le_mul_of_nonneg_left (norm_le_insert' (movedForm S A A' μ x) (A' μ x)) hsi.le
    rw [pow_one] at h2
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    linarith only [h2, h3, h4, h6, hr0 i]
  · -- the differences of the form
    obtain ⟨m, hm, him, X', -, hb', E⟩ := hloc i x hx
    have hin : i ≤ n := hx.le.trans hjn
    have h1 := hq.form_grad m x hm μ ν (plaqIn_mono S hfin hP)
    have h2 := hquant hx.le him hρ₁ hgr₁ (k := 2) (by norm_num) (norm_nonneg _) h1 (he₁ i hin)
    have h3 := E.form_grad μ ν x (hplX hb' hP)
    have h4 := mul_le_mul_of_nonneg_left (norm_le_insert' (Transports.gradU (aC S) U (movedForm S A A') (μ, ν) x)
      (Transports.gradU (aC S) U A' (μ, ν) x)) (sq_nonneg (sp S.L S.k i))
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    linarith only [h2, h3, h4, h6, hr0 i]
  · have hD0 : ∀ (V : Cfg), (∀ μ x, V μ x ∈ G.complexified) → D0 (aC S) V ψ' μ x ∈ G.lieC := fun V hV =>
      (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hV μ x) (hψl _)) (hψl _))
    have h1 := (G.lieCSubmodule hG).sub_mem (Ds2_mem (aC S) hG hq.pair_mem hK' μ x) (Ds2_mem (aC S) hG hUr hK' μ x)
    have h2 := (G.lieCSubmodule hG).sub_mem (hD0 _ hq.pair_mem) (hD0 _ hUr)
    have hmov' : ∀ μ x, expMul (aC S) A Ub μ x ∈ G.complexified := fun μ x =>
      G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • A μ x, (G.lieCSubmodule hG).smul_mem _ (hAl μ x), by rw [mul_smul]⟩)
        (hq.pair_mem μ x)
    have h3 : Fcur S hG Ub A μ x ∈ G.lieC := (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
      (current_mem (aC S) hG hmov' μ x) (current_mem (aC S) hG hq.pair_mem μ x)) (Ds2_mem (aC S) hG hq.pair_mem hK' μ x)
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      (hq.p_mem μ x (interior_mono S hfin hI)) h1) h2) h3
  · have h1 : D1 (aC S) Ub A ν μ x = -D1 (aC S) Ub A μ ν x := (neg_sub _ _).symm
    show K ν μ x + D1 (aC S) Ub A ν μ x = -(K μ ν x + D1 (aC S) Ub A μ ν x)
    rw [hq.K_skew μ ν x hne (plaqIn_mono S hfin hP), h1, neg_add]
  · have hadd : Ds2 (aC S) U (K + D1 (aC S) Ub A) μ x = Ds2 (aC S) U K μ x + Ds2 (aC S) U (D1 (aC S) Ub A) μ x := by
      have := congrFun (congrFun (Ds2_add_smul (aC S) U K (D1 (aC S) Ub A) 1) μ) x
      simpa using this
    simp only [movedSecond, pMoved]
    rw [hq.second μ x (interior_mono S hfin hI), hadd, RetainedSmallField.D0_add]
    abel
  · -- the values of `K`
    obtain ⟨m, hm, him, X', -, hb', E⟩ := hloc i x hx
    have h1 := hq.K_sup m x hm μ ν hne (plaqIn_mono S hfin hP)
    have h2 := hquant hx.le him hρJ hgrJ (k := 2) (by norm_num) (norm_nonneg _) h1 (heJ i (hx.le.trans hjn))
    have h3 := E.K_sup μ ν x hne (hplX hb' hP)
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (K μ ν x) (D1 (aC S) Ub A μ ν x)) (sq_nonneg (sp S.L S.k i))
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    show sp S.L S.k i ^ 2 * ‖K μ ν x + D1 (aC S) Ub A μ ν x‖ ≤ _
    linarith only [h2, h3, h4, h6, hr0 i]
  · -- the Hölder number of `K`
    obtain ⟨m, hm, him, X', -, hb', E⟩ := hloc i x hx
    have hbox' : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X' := fun z hz => by
      refine hb' z (hbox hz) ((pairBox_dist S _ (squareOffsets_range μ ν) x x' z hz).trans ?_)
      have e : sp S.L S.k i = a0 S * (S.L : ℝ) ^ i := by simp only [sp, a0]; ring
      have h1 : (Blocks.dinf x x' : ℝ) ≤ (S.L : ℝ) ^ i := by exact_mod_cast (Blocks.dinf_le_d1 x x').trans hd
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      rw [e]
      have h3 := ha0 i
      rw [e] at h3
      linarith only [h2, h3]
    have h1 := hq.K_holder m x hm μ ν x' γ hne (hbox.trans hXY) hxx (hd.trans (Nat.pow_le_pow_right S.Lpos him)) hγ
    have h2 := hquant hx.le him hρJ hgrJ (k := 2) (by norm_num) (mul_nonneg (by positivity) (norm_nonneg _)) h1
      (heJ i (hx.le.trans hjn))
    have h3 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-Q.βd) *
        ‖Ad (U.hol γ) (D1 (aC S) Ub A μ ν x') - D1 (aC S) Ub A μ ν x‖ ≤ holder2On S X' i U Q.βd (D1 (aC S) Ub A) :=
      (holderNormOn_le_iff (f := fun q : Fin 4 × Fin 4 => D1 (aC S) Ub A q.1 q.2) holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ
        ⟨hne, hbox'⟩ hxx hd hγ
    have h3' := (mul_le_mul_of_nonneg_left h3 (sq_nonneg (sp S.L S.k i))).trans E.K_holder
    have h5 : ‖Ad (U.hol γ) (K μ ν x' + D1 (aC S) Ub A μ ν x') - (K μ ν x + D1 (aC S) Ub A μ ν x)‖ ≤
        ‖Ad (U.hol γ) (K μ ν x') - K μ ν x‖ + ‖Ad (U.hol γ) (D1 (aC S) Ub A μ ν x') - D1 (aC S) Ub A μ ν x‖ := by
      rw [Ad_add, add_sub_add_comm]
      exact norm_add_le _ _
    have h7 := hrp hxx him ‖Ad (U.hol γ) (K μ ν x') - K μ ν x‖ (norm_nonneg _)
    have hw0 : (0 : ℝ) ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-Q.βd) := by positivity
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hw0) (sq_nonneg (sp S.L S.k i))
    have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (sp S.L S.k i))
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    rw [mul_add, mul_add] at h8
    show sp S.L S.k i ^ 2 * (_ * ‖Ad (U.hol γ) (K μ ν x' + D1 (aC S) Ub A μ ν x') - (K μ ν x + D1 (aC S) Ub A μ ν x)‖) ≤ _
    linarith only [h2, h3', h8, h9, h6, hr0 i]
  · -- the values of `ψ`
    obtain ⟨m, hm, him, -⟩ := hloc i x hx
    have h1 := hq.ψ_sup m x hm (hfin hxX)
    have h2 := hquant hx.le him hρJ hgrJ (k := 2) (by norm_num) (norm_nonneg _) h1 (heJ i (hx.le.trans hjn))
    have h3 : ‖ψ' x‖ ≤ sup0On S X ψ' := le_supOn (P := fun y : Fine => y ∈ fineSet S X) (f := fun y => ‖ψ' y‖) hxX
    have h3' := hscale (hx.le.trans hjn) (norm_nonneg _) ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans hψ1)
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (ψ x) (ψ' x)) (sq_nonneg (sp S.L S.k i))
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    show sp S.L S.k i ^ 2 * ‖ψ x + ψ' x‖ ≤ _
    linarith only [h2, h3', h4, h6, hr0 i]
  · -- the Hölder number of `ψ`
    obtain ⟨m, hm, him, -⟩ := hloc i x hx
    have hin := hx.le.trans hjn
    have h1 := hq.ψ_holder m x hm x' γ (hbox.trans hXY) hxx (hd.trans (Nat.pow_le_pow_right S.Lpos him)) hγ
    have h2 := hquant hx.le him hρJ hgrJ (k := 2) (by norm_num) (mul_nonneg (by positivity) (norm_nonneg _)) h1 (heJ i hin)
    have h3 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-Q.βd) * ‖Ad (U.hol γ) (ψ' x') - ψ' x‖ ≤ holder0On S X n U Q.βd ψ' :=
      (holderNormOn_le_iff (f := fun _ : Unit => ψ') holderNormOn_nonneg).1 le_rfl () x x' γ hbox hxx
        (hd.trans (Nat.pow_le_pow_right S.Lpos hin)) hγ
    have h3' := hscale hin (mul_nonneg (by positivity) (norm_nonneg _)) ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans hψ2)
    have h5 : ‖Ad (U.hol γ) (ψ x' + ψ' x') - (ψ x + ψ' x)‖ ≤
        ‖Ad (U.hol γ) (ψ x') - ψ x‖ + ‖Ad (U.hol γ) (ψ' x') - ψ' x‖ := by
      rw [Ad_add, add_sub_add_comm]
      exact norm_add_le _ _
    have h7 := hrp hxx him ‖Ad (U.hol γ) (ψ x') - ψ x‖ (norm_nonneg _)
    have h7' := hrp hxx hin ‖Ad (U.hol γ) (ψ' x') - ψ' x‖ (norm_nonneg _)
    have hw0 : (0 : ℝ) ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-Q.βd) := by positivity
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hw0) (sq_nonneg (sp S.L S.k i))
    have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (sp S.L S.k i))
    have h9' := mul_le_mul_of_nonneg_left h7' (sq_nonneg (sp S.L S.k i))
    have h6 := mul_le_mul_of_nonneg_right hC₂13 (hr0 i)
    rw [mul_add, mul_add] at h8
    show sp S.L S.k i ^ 2 * (_ * ‖Ad (U.hol γ) (ψ x' + ψ' x') - (ψ x + ψ' x)‖) ≤ _
    linarith only [h2, h3', h8, h9, h9', h6, hr0 i]
  · -- the remainder
    obtain ⟨m, hm, him, X', -, hb', E⟩ := hloc i x hx
    have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := hq.p_sup m x hm μ (interior_mono S hfin hI)
    have h2 := hquant hx.le him hρJ hgrJ (k := 3) (by norm_num) (norm_nonneg _) h1 (heJ i (hx.le.trans hjn))
    have h3 := E.p_sup μ x (hinX hb' hI)
    have e : pMoved S hG Ub U p A ψ' μ x = p μ x + pMoved S hG Ub U 0 A ψ' μ x := by
      simp only [pMoved, Pi.zero_apply, zero_add, add_assoc]
    have h4 := mul_le_mul_of_nonneg_left (norm_add_le (p μ x) (pMoved S hG Ub U 0 A ψ' μ x)) (pow_pos hsi 3).le
    have h6 : (1 + 3 * (512 * (N : ℝ))) * r i ≤ C₂ * r i :=
      mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith only [hN1]) (hr0 i)
    rw [e]
    linarith only [h2, h3, h4, h6]

end Step

end CoreLean.WilsonLoop

end
