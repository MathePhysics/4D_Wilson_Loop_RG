/-
`prop:sf-vector` of BALABAN_CORE.tex, the map `𝒵 = -𝖪(𝐔) - Δ'(𝐔)` of (H2) on the fine lattice (`a₀ = 1`), at
`𝐔 = e^{iX}`, composed with the projection `π` onto `𝔤^c`: the step (1) of the proof.

* `kop_bond_le`: `|(𝖪(𝐔)C)_μ(x)| ≤ 60·10α₁L⁴a_{j(x)}^{-2}m₀(C, x)` (`lem:current-expansion`(ii) with `plaq_cfgX`);
* `LapV`, `Zop`: `𝒵u = π(Δ_𝐔u - Δ(𝐔)u - D_𝐔D^*_𝐔u) = -π(Δ'(𝐔)u + 𝖪(𝐔)u)` (`Zop_apply`);
* `Zop_local`: `(𝒵u)(z)` depends on the values of `u` at `z + e`, `e ∈ {-1, 0, 1}⁴`, only;
* `Zc`: the coefficients of `𝒵` (`coeffOf`), with `hZrep` (`Zop_rep`) and the bound `Zc_norm_le`:
  `‖𝒵_e(z)‖ ≤ C_𝒵α₁L⁴a_{j(z)}^{-2}`, `C_𝒵 = 4√N(1451520N√N + 600)`.
-/
import CoreLean.SFInterchange
import CoreLean.SFLocalCoeff
import CoreLean.CurrentExpansion

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal ConcretePairing LatticeKappa MovedPlaquette SmallPlaquettes
  LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

lemma three_le_NF : 3 ≤ NF := by
  rw [SequenceAverages.N0_eq]
  have h1 : S.L ≤ S.L ^ (S.mT + S.k) := Nat.le_self_pow (by have := S.one_le_mT; omega) _
  have := S.three_le_L
  omega

/-- **`lem:current-expansion`(ii) at `𝐔 = e^{iX}`**: `|(𝖪(𝐔)C)_μ(x)| ≤ 60·10α₁L⁴a_{j(x)}^{-2}m₀(C, x)`. -/
theorem kop_bond_le (G : GaugeGroup N) [NeZero N] (hRML : (S.L : ℝ) < RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hα : α₁ ≤ 1 / 512)
    (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (C : Fin 4 → Site NF → Mat) (μ : Fin 4) (x : Site NF) :
    ‖Kop a1 (cfgX X) C μ x‖ ≤ 60 * (10 * α₁ * (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ jj x)⁻¹) ^ 2) * m0 S C x := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set i := jj x - 2
  have hscale : ∀ z, jj x ≤ jj z + 2 → z ∈ (S.toDomSeq).Ω i := fun z hz =>
    S.toDomSeq.Ω_anti (show i ≤ jj z by simp only [i]; omega) (S.toDomSeq.mem_sc z)
  have hcorner : ∀ z, (∃ a b s t, z = nbz S x a b s t) → z ∈ (S.toDomSeq).Ω i := by
    rintro z ⟨a, b, s, t, rfl⟩
    have h := nbz_le S hRML le_rfl (by simp) (fun _ => (0 : ℝ)) (fun _ _ => by simp) x a b s t
    exact hscale _ h.1
  have hLi : ((S.L : ℝ) ^ i)⁻¹ ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    rw [← pow_add]
    exact pow_le_pow_right₀ hL1 (by simp only [i]; omega)
  have hLj1 : ((S.L : ℝ) ^ jj x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set ω := 10 * α₁ * (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ jj x)⁻¹) ^ 2 with hωdef
  have hPl : ∀ ν, ν ≠ μ → ‖((plaq (cfgX X) ν μ (x - unit NF ν) : GLN) : Mat) - 1‖ ≤ ω := by
    intro ν _
    have c1 : x - unit NF ν ∈ (S.toDomSeq).Ω i := hcorner _ ⟨ν, 0, 0, 1, by simp [nbz, sgnv, sub_eq_add_neg]⟩
    have c2 : x - unit NF ν + unit NF ν ∈ (S.toDomSeq).Ω i :=
      hcorner _ ⟨0, 0, 1, 1, by simp [nbz, sgnv]⟩
    have c3 : x - unit NF ν + unit NF μ ∈ (S.toDomSeq).Ω i :=
      hcorner _ ⟨ν, μ, 0, 2, by simp [nbz, sgnv]; abel⟩
    have c4 : x - unit NF ν + unit NF ν + unit NF μ ∈ (S.toDomSeq).Ω i :=
      hcorner _ ⟨μ, 0, 2, 1, by simp [nbz, sgnv]⟩
    have hp := plaq_cfgX S G hN hX hα0 hα ν μ (x - unit NF ν) i c1 c2 c3 c4
    refine hp.trans ?_
    have h2 : ((S.L : ℝ) ^ i)⁻¹ ^ 2 ≤ ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj x)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLi 2
    calc 10 * α₁ * ((S.L : ℝ) ^ i)⁻¹ ^ 2 ≤ 10 * α₁ * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj x)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ω := by rw [hωdef]; ring
  have hω1 : ω ≤ 1 / 48 := by
    have hq : (((S.L : ℝ) ^ jj x)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hLj1
    have : ω ≤ 10 * α₁ * (S.L : ℝ) ^ 4 := by
      rw [hωdef]; exact mul_le_of_le_one_right (by positivity) hq
    nlinarith
  have he : Real.exp (2 * α₁) ≤ 2 := by
    calc Real.exp (2 * α₁) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have htrivG : IsGField G (triv : Config N NF) := fun _ _ => G.carrier.one_mem
  have hAdb : ∀ ρ z (Z : Mat), ‖Ad (cfgX X ρ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (cfgX X ρ z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    intro ρ z Z
    have h := small_Ad G triv htrivG X ρ z (α₁ := α₁) zero_le_one (by simpa using X_le_one S hX hα0 ρ z) Z
    rw [← cfgX_move] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
      h.2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩
  have hV : ∀ ν, ν ≠ μ → ∀ Z : Mat, ‖Ad ((cfgX X).val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖ := fun ν _ Z => by
    have hv : (cfgX X).val ⟨x, ν, false⟩ = (cfgX X ν (x - unit NF ν))⁻¹ := rfl
    rw [hv]; exact (hAdb ν _ Z).2
  have hR : ∀ ν, ν ≠ μ → ∀ Z : Mat, ‖Ad (cfgX X μ (x - unit NF ν)) Z‖ ≤ 2 * ‖Z‖ := fun ν _ Z => (hAdb μ _ Z).1
  have hm : ∀ ν, ν ≠ μ → ‖C ν (x + unit NF μ - unit NF ν)‖ ≤ m0 S C x := fun ν _ => by
    have e : x + unit NF μ - unit NF ν = nbz S x μ ν 2 0 := by simp [nbz, sgnv, sub_eq_add_neg]
    rw [e]; exact le_m0 S C x _ _ _ _ _
  have h := norm_Kop_le a1 (cfgX X) C μ x hPl hω1 hV hR hm
  have hna : ‖a1‖ = 1 := by simp [a1]
  rw [hna, inv_one, one_pow, mul_one] at h
  exact h

/-! ### The operator `𝒵` -/

/-- The covariant Laplacian of the components, `(Δ_𝐔u)_μ = Δ_𝐔u_μ`. -/
def LapV (U : Config N NF) : Module.End ℂ (Fin 4 → Site NF → Mat) :=
  LinearMap.pi fun μ => (Ds1L a1 U ∘ₗ D0L a1 U) ∘ₗ LinearMap.proj μ

lemma LapV_apply (U : Config N NF) (u : Fin 4 → Site NF → Mat) (μ : Fin 4) (x : Site NF) :
    LapV S U u μ x = Lap a1 U (u μ) x := rfl

/-- **The map `𝒵`** of (H2), composed with `π`: `𝒵u = π(Δ_𝐔u - Δ(𝐔)u - D_𝐔D^*_𝐔u)`. -/
def Zop {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat) :
    Module.End ℂ (Fin 4 → Site NF → Mat) :=
  -(piF1 hG Set.univ ∘ₗ (hessLin a1 hG (by simp [a1]) (cfgX X) + D0L a1 (cfgX X) ∘ₗ Ds1L a1 (cfgX X) -
    LapV S (cfgX X)))

/-- `𝒵u = -π(Δ'(𝐔)u + 𝖪(𝐔)u)`. -/
lemma Zop_apply {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (u : Fin 4 → Site NF → Mat) (μ : Fin 4) (z : Site NF) :
    Zop S hG X u μ z = -piProj hG (hessOp' a1 hG (cfgX X) u μ z + Kop a1 (cfgX X) u μ z) := by
  have e : (hessLin a1 hG (by simp [a1]) (cfgX X) + D0L a1 (cfgX X) ∘ₗ Ds1L a1 (cfgX X) - LapV S (cfgX X)) u μ z =
      hessOp' a1 hG (cfgX X) u μ z + Kop a1 (cfgX X) u μ z := by
    show Ds2 a1 (cfgX X) (D1 a1 (cfgX X) u) μ z + hessOp' a1 hG (cfgX X) u μ z +
        Dfw a1 (cfgX X) μ (Ds1 a1 (cfgX X) u) z - Lap a1 (cfgX X) (u μ) z = _
    simp only [Kop]; abel
  simp only [Zop, LinearMap.neg_apply, LinearMap.comp_apply, Pi.neg_apply]
  rw [piF1_univ_apply, e]

lemma castS_e4 (a : Fin 4) : castS (n := NF) (e4 a) = unit NF a := by
  funext ν; simp only [castS, e4, unit, Pi.single_apply]; split_ifs <;> simp

lemma castS_neg (w : Fin 4 → ℤ) : castS (n := NF) (-w) = -castS w := by funext ν; simp [castS]

lemma castS_sub (w w' : Fin 4 → ℤ) : castS (n := NF) (w - w') = castS w - castS w' := by funext ν; simp [castS]

lemma castS_zero' : castS (n := NF) (0 : Fin 4 → ℤ) = 0 := by funext ν; simp [castS]

lemma e4_mem_Eoff (a : Fin 4) : e4 a ∈ Eoff := by
  refine Fintype.mem_piFinset.2 fun κ => ?_
  simp only [e4, Pi.single_apply, Finset.mem_Icc]; split_ifs <;> norm_num

lemma neg_e4_mem_Eoff (a : Fin 4) : -e4 a ∈ Eoff := by
  refine Fintype.mem_piFinset.2 fun κ => ?_
  simp only [e4, Pi.neg_apply, Pi.single_apply, Finset.mem_Icc]; split_ifs <;> norm_num

lemma e4_sub_mem_Eoff {a b : Fin 4} (hab : a ≠ b) : e4 a - e4 b ∈ Eoff := by
  refine Fintype.mem_piFinset.2 fun κ => ?_
  simp only [e4, Pi.sub_apply, Pi.single_apply, Finset.mem_Icc]
  split_ifs with h1 h2 <;> first | norm_num | exact absurd (h1.symm.trans h2) hab

lemma zero_mem_Eoff : (0 : Fin 4 → ℤ) ∈ Eoff := by
  refine Fintype.mem_piFinset.2 fun κ => ?_; simp

section Agree

variable {S}

lemma agree0 {u u' : Fin 4 → Site NF → Mat} {z : Site NF}
    (hag : ∀ e ∈ (Eoff : Finset (Fin 4 → ℤ)), ∀ k, u k (z + castS (n := NF) e) = u' k (z + castS (n := NF) e))
    (k : Fin 4) : u k z = u' k z := by
  have h := hag 0 zero_mem_Eoff k
  rw [castS_zero', add_zero] at h
  exact h

lemma agreeP {u u' : Fin 4 → Site NF → Mat} {z : Site NF}
    (hag : ∀ e ∈ (Eoff : Finset (Fin 4 → ℤ)), ∀ k, u k (z + castS (n := NF) e) = u' k (z + castS (n := NF) e))
    (a k : Fin 4) : u k (z + unit NF a) = u' k (z + unit NF a) := by
  have h := hag (e4 a) (e4_mem_Eoff a) k
  rw [castS_e4] at h
  exact h

lemma agreeM {u u' : Fin 4 → Site NF → Mat} {z : Site NF}
    (hag : ∀ e ∈ (Eoff : Finset (Fin 4 → ℤ)), ∀ k, u k (z + castS (n := NF) e) = u' k (z + castS (n := NF) e))
    (a k : Fin 4) : u k (z - unit NF a) = u' k (z - unit NF a) := by
  have h := hag (-e4 a) (neg_e4_mem_Eoff a) k
  rw [castS_neg, castS_e4, ← sub_eq_add_neg] at h
  exact h

lemma agreePM {u u' : Fin 4 → Site NF → Mat} {z : Site NF}
    (hag : ∀ e ∈ (Eoff : Finset (Fin 4 → ℤ)), ∀ k, u k (z + castS (n := NF) e) = u' k (z + castS (n := NF) e))
    {a b : Fin 4} (hab : a ≠ b) (k : Fin 4) :
    u k (z + unit NF a - unit NF b) = u' k (z + unit NF a - unit NF b) := by
  have h := hag (e4 a - e4 b) (e4_sub_mem_Eoff hab) k
  rw [castS_sub, castS_e4, castS_e4, ← add_sub_assoc] at h
  exact h

end Agree

/-- **`𝒵` is local**: `(𝒵u)(z)` depends on the values of `u` at `z + e`, `e ∈ {-1, 0, 1}⁴`, only
(`hessOp'_local`, `Kop_eq`, `comm_eq`). -/
theorem Zop_local {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (u u' : Fin 4 → Site NF → Mat) (z : Site NF)
    (hag : ∀ e ∈ Eoff, ∀ k, u k (z + castS e) = u' k (z + castS e)) (k : Fin 4) :
    Zop S hG X u k z = Zop S hG X u' k z := by
  rw [Zop_apply, Zop_apply]
  have ha : a1 ≠ 0 := by simp [a1]
  have hH : hessOp' a1 hG (cfgX X) u k z = hessOp' a1 hG (cfgX X) u' k z := by
    refine hessOp'_local a1 hG ha (cfgX X) (cfgX X) u u' k z (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) ?_
    intro μ' ν' y hlt hc
    have hne : μ' ≠ ν' := ne_of_lt hlt
    have hy : y = z ∨ y = z - unit NF ν' ∨ y = z - unit NF μ' := by
      rcases hc with ⟨_, rfl | hy⟩ | ⟨_, hy | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (eq_sub_of_add_eq hy))
      · exact Or.inr (Or.inr (eq_sub_of_add_eq hy))
      · exact Or.inl rfl
    rcases hy with rfl | rfl | rfl
    · exact ⟨agree0 hag _, agreeP hag _ _, agreeP hag _ _, agree0 hag _⟩
    · have e1 : z - unit NF ν' + unit NF μ' = z + unit NF μ' - unit NF ν' := by abel
      have e2 : z - unit NF ν' + unit NF ν' = z := by abel
      rw [e1, e2]
      exact ⟨agreeM hag _ _, agreePM hag hne _, agree0 hag _, agreeM hag _ _⟩
    · have e1 : z - unit NF μ' + unit NF μ' = z := by abel
      have e2 : z - unit NF μ' + unit NF ν' = z + unit NF ν' - unit NF μ' := by abel
      rw [e1, e2]
      exact ⟨agreeM hag _ _, agree0 hag _, agreePM hag (Ne.symm hne) _, agreeM hag _ _⟩
  have hK : Kop a1 (cfgX X) u k z = Kop a1 (cfgX X) u' k z := by
    rw [Kop_eq, Kop_eq]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [comm_eq, comm_eq]
    have hv : u ν (z + unit NF k - unit NF ν) = u' ν (z + unit NF k - unit NF ν) := by
      by_cases h : k = ν
      · subst h; rw [add_sub_cancel_right]; exact agree0 hag _
      · exact agreePM hag h _
    rw [hv]
  rw [hH, hK]

/-- The coefficients `𝒵_e(z)` of `𝒵`. -/
def Zc {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat) :
    Site NF → (Fin 4 → ℤ) → (VS N 4 →L[ℝ] VS N 4) :=
  coeffOf (Zop S hG X)

/-- **`hZrep`**: `(𝒵u)(z) = Σ_e𝒵_e(z)u(z + e)`. -/
theorem Zop_rep {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (u : Fin 4 → Site NF → Mat) (z : Site NF) :
    (vecOf fun k => Zop S hG X u k z) = ∑ e ∈ Eoff, Zc S hG X z e (vecOf fun k => u k (z + castS e)) :=
  coeff_rep (three_le_NF S) (Zop S hG X) (fun u u' z hag k => Zop_local S hG X u u' z hag k) u z

/-- `m₀(δ_pv, x) ≤ 576‖v‖`. -/
lemma m0_insF_le (p : Site NF) (v : VS N 4) (x : Site NF) : m0 S (insF p v) x ≤ 576 * ‖v‖ := by
  have h1 : ∀ ρ w, ‖insF p v ρ w‖ ≤ ‖v‖ := fun ρ w => by
    simp only [insF]; split_ifs
    · exact norm_matOf_le v ρ
    · simp
  unfold m0
  calc ∑ ρ, ∑ a, ∑ b, ∑ s, ∑ t, ‖insF p v ρ (nbz S x a b s t)‖
      ≤ ∑ _ρ : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _s : Fin 3, ∑ _t : Fin 3, ‖v‖ := by
        gcongr with ρ _ a _ b _ s _ t _; exact h1 _ _
    _ = 576 * ‖v‖ := by simp; ring

/-- **The coefficients of `𝒵`**: `‖𝒵_e(z)‖ ≤ 23040√N(252N√N + 60)α₁L⁴a_{j(z)}^{-2}`. -/
theorem Zc_norm_le (G : GaugeGroup N) [NeZero N] (hG : G.LieInput) (hRML : (S.L : ℝ) < RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hα : α₁ ≤ 1 / 512)
    (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (z : Site NF) (e : Fin 4 → ℤ) :
    ‖Zc S hG X z e‖ ≤
      23040 * Real.sqrt N * (252 * N * Real.sqrt N + 60) * α₁ * (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ jj z)⁻¹) ^ 2 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine coeffOf_norm_le _ z e (by positivity) fun v => ?_
  set C := insF (z + castS e) v
  set ω := 10 * α₁ * (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ jj z)⁻¹) ^ 2 with hωd
  have hω0 : 0 ≤ ω := by positivity
  have hm := m0_insF_le S (z + castS e) v z
  have hk : ∀ k, hs (Zop S hG X C k z) ≤ (252 * N * Real.sqrt N + 60) * ω * (576 * ‖v‖) := by
    intro k
    rw [Zop_apply, SupportCont.hs_neg]
    refine (hs_proj_le hG _).trans ((hs_add_le _ _).trans ?_)
    have h1 := (hs_le_opNorm hN0 (hessOp' a1 hG (cfgX X) C k z)).trans (hess_bond_le S hG hRML hX hα0 hα C k z)
    have h2 := (hs_le_opNorm hN0 (Kop a1 (cfgX X) C k z)).trans (kop_bond_le S G hRML hX hα0 hα hω C k z)
    have hm0 : 0 ≤ m0 S C z := by unfold m0; positivity
    calc hs (hessOp' a1 hG (cfgX X) C k z) + hs (Kop a1 (cfgX X) C k z)
        ≤ 252 * ((N : ℝ) * √N) * ω * m0 S C z + 60 * ω * m0 S C z := by
          rw [hωd]; linarith
      _ = (252 * N * Real.sqrt N + 60) * ω * m0 S C z := by ring
      _ ≤ (252 * N * Real.sqrt N + 60) * ω * (576 * ‖v‖) := by gcongr
  refine (norm_vecOf_le _).trans ?_
  calc Real.sqrt N * ∑ k, hs (Zop S hG X C k z)
      ≤ Real.sqrt N * ∑ _k : Fin 4, (252 * N * Real.sqrt N + 60) * ω * (576 * ‖v‖) := by
        gcongr with k; exact hk k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hωd]; push_cast; ring

/-- The number `C_𝒵 = 23040√N(252N√N + 60)`. -/
def CZ (N : ℕ) : ℝ := 23040 * Real.sqrt N * (252 * N * Real.sqrt N + 60)

lemma card_Eoff : (Eoff : Finset (Fin 4 → ℤ)).card = 81 := by
  simp [Eoff, Fintype.card_piFinset]

/-- **The hypothesis `hZs` of `lem:sf-local` for `𝒵`**: on the box `Q₈` about a site of a scale `j ≥ 2`,
`a_j²Σ_e‖𝒵_e‖ ≤ 81C_𝒵α₁L⁶ ≤ 1/4`. -/
theorem hZs_Zc (G : GaugeGroup N) [NeZero N] (hG : G.LieInput) (hRML : (S.L : ℝ) < RMS)
    (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hα : α₁ ≤ 1 / 512)
    (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
    (x : Site NF) (z : Fin 4 → ℤ) (hz : InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 z) :
    ((S.L : ℝ) ^ jj x) ^ 2 * ∑ e ∈ Eoff, ‖Zc S hG X (castS z) e‖ ≤ 1 / 4 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsc : jj x ≤ jj (castS (n := NF) z) + 1 := by
    have h := box_mem_Ω S hRM8 x (show (8 : ℝ) ≤ 9 + 2 * S.L by linarith) hz
    have := ((S.toDomSeq).mem_iff (castS z) _).1 (S.mem_toDomSeq_Ω.2 h)
    omega
  have hCZ : 0 ≤ CZ N := by unfold CZ; positivity
  have hpow : ((S.L : ℝ) ^ jj x) ^ 2 * (((S.L : ℝ) ^ jj (castS (n := NF) z))⁻¹) ^ 2 ≤ (S.L : ℝ) ^ 2 := by
    rw [← mul_pow, ← div_eq_mul_inv]
    · have : (S.L : ℝ) ^ jj x / (S.L : ℝ) ^ jj (castS (n := NF) z) ≤ S.L := by
        rw [div_le_iff₀ (by positivity), ← pow_succ']
        exact pow_le_pow_right₀ hL1 (by omega)
      exact pow_le_pow_left₀ (by positivity) this 2
  calc ((S.L : ℝ) ^ jj x) ^ 2 * ∑ e ∈ Eoff, ‖Zc S hG X (castS z) e‖
      ≤ ((S.L : ℝ) ^ jj x) ^ 2 * ∑ _e ∈ (Eoff : Finset (Fin 4 → ℤ)),
          CZ N * α₁ * (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ jj (castS (n := NF) z))⁻¹) ^ 2 := by
        gcongr with e _
        have h := Zc_norm_le S G hG hRML hX hα0 hα hω (castS z) e
        unfold CZ; linarith
    _ = 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 *
          (((S.L : ℝ) ^ jj x) ^ 2 * (((S.L : ℝ) ^ jj (castS (n := NF) z))⁻¹) ^ 2) := by
        rw [Finset.sum_const, card_Eoff, nsmul_eq_mul]; push_cast; ring
    _ ≤ 81 * CZ N * α₁ * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ 2 := by gcongr
    _ ≤ 1 / 4 := by nlinarith

end SFBounds
end CoreLean

end
