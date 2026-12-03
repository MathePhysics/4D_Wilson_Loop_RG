/-
The sup bound of `lem:walk-units`(iii) for `𝒟F𝒟'λ` in the frame of the local sequence of a cube (BALABAN_CORE.tex,
`eq:unit-second-bounds`, first line): for `λ` supported in `Δ̃(y')`, bounded by `Λ` and with the modulus `Λ_m` at the
scale `j(y')` and the exponent `β ≤ 1/2`.

* `near_vals`, `near_grad`, `near_Dstar`: the values of `G'f`, of `𝒟G'f`, and of `G'𝒟'g` for sources supported within
  `2a_{j(y')}` of `y'` (`near_src` with `values`, `gradient`, `Dbw_gradient`, `Dstar_values`);
* `mu_bounds`: the support and the bound of `(∂_𝒟h)T_𝒟λ`;
* `sup_DFD`: `𝒟F𝒟'λ = h^𝒟(𝒟v₁ - 𝒟v₂) + (∂_𝒟h)(v₁ - v₂)` with `v₁ = G'𝒟'(hλ)`, `v₂ = G'((∂_{𝒟'}h)T_{𝒟'}λ)`
  (`eq:unit-leibniz`), `𝒟v₁` by `sec_v1`, the other three by the bounds above.
-/
import CoreLean.WalkUnitsSec

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The factor of `near_src`. -/
def NSf (T : SeqDom) (δ : ℝ) : ℝ :=
  Real.exp (7 / 8 * δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ)

lemma NSf_nonneg (T : SeqDom) (δ : ℝ) : 0 ≤ NSf T δ := by
  unfold NSf; have := c1_nonneg' T δ; positivity

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **`|G'f(x)|`** for `f` supported within `2a_{j(y')}` of `y'`. -/
theorem near_vals {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ) :
    hs (Gp' T.toDomSeq (cfgX X) W ΩD f x) ≤
      Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * NSf T δ *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * Λ := by
  have hCv := (consts_nonneg H).1
  have h := near_src H (Gp' T.toDomSeq (cfgX X) W ΩD) (y := y) (x := x) hy'
    (K := Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y)) (by positivity)
    (fun w hw l hl Λ' hΛ' hlb => (H.values hy hw hx hΛ' hl hlb).trans (le_of_eq (by ring))) hΛ hfs hfb
  refine h.trans (le_of_eq ?_)
  unfold NSf; ring

set_option maxHeartbeats 3200000 in
/-- **`|𝒟G'f(x)|`** for `f` supported within `2a_{j(y')}` of `y'`, either kind. -/
theorem near_grad {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ)
    (b : Bool) (κ : Fin 4) :
    hs (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f) x) ≤
      2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
        (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * Real.exp (-(7 / 8 * δ * T.dF y y')) * Λ := by
  have hCg := (consts_nonneg H).2
  have hδ := H.hδ0
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have h1 : (1 : ℝ) ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 7 / 8 * δ * (T.L + 4)); nlinarith
  have hblk : ∀ w ∈ detB T.toDomSeq, ∀ l : Site (SequenceAverages.N0 T) → Mat,
      (∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) → ∀ Λ' : ℝ, 0 ≤ Λ' → (∀ x', hs (l x') ≤ Λ') →
        hs ((DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) l x) ≤
          2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
            (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (-(7 / 8 * δ * T.dF y w)) * Λ' := by
    intro w hw l hl Λ' hΛ' hlb
    have e : (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) l x =
        Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD l) x := rfl
    rw [e]
    cases b
    · rw [Dd_false]
      exact (H.Dbw_gradient hy hw hx hΛ' hl hlb κ).trans (le_of_eq (by ring))
    · rw [Dd_true]
      refine (H.gradient hy hw hx hΛ' hl hlb κ).trans ?_
      have : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y w)) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ') := by positivity
      calc _ ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
            Real.exp (-(7 / 8 * δ * T.dF y w)) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ')) :=
            le_mul_of_one_le_left this h1
        _ = _ := by ring
  have e : Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f) x =
      (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) f x := rfl
  rw [e]
  have h := near_src H (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) (y := y) (x := x) hy'
    (by positivity) hblk hΛ hfs hfb
  refine h.trans (le_of_eq ?_)
  unfold NSf; ring

set_option maxHeartbeats 3200000 in
/-- **`|G'𝒟'g(x)|`** for `g` supported in `Δ̃(y')`, either kind: the source is `D^*` of `g` or of
`-Ad_{𝐔(·, · + e_ν)}g(· + e_ν)` (`Dfw_eq_Dbw`), supported within `2a_{j(y')}` of `y'`. -/
theorem near_Dstar {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {g : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hgs : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → g x' = 0) (hgb : ∀ x', hs (g x') ≤ Λ)
    (b' : Bool) (ν : Fin 4) :
    hs (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν g) x) ≤
      Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * (2 * Λ) := by
  have hCv := (consts_nonneg H).1
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := one_le_pow₀ hL1
  have hblk : ∀ w ∈ detB T.toDomSeq, ∀ l : Site (SequenceAverages.N0 T) → Mat,
      (∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) → ∀ Λ' : ℝ, 0 ≤ Λ' → (∀ x', hs (l x') ≤ Λ') →
        hs ((Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) l x) ≤
          Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y *
            Real.exp (-(7 / 8 * δ * T.dF y w)) * Λ' := by
    intro w hw l hl Λ' hΛ' hlb
    have e : (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) l x =
        Gp' T.toDomSeq (cfgX X) W ΩD
          (Ds1L a1 (cfgX X) (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l)) x := rfl
    rw [e]
    refine (H.Dstar_values hy hw hx hΛ' (fun μ x' hx' => ?_) (fun μ x' => ?_)).trans (le_of_eq (by ring))
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hl x' hx'
      · rw [Pi.single_eq_of_ne hne]; rfl
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hlb x'
      · rw [Pi.single_eq_of_ne hne]; simp only [Pi.zero_apply, RegularAverages.hs_zero']; exact hΛ'
  -- the source as a backward difference
  obtain ⟨g', hDg, hg's, hg'b⟩ : ∃ g' : Site (SequenceAverages.N0 T) → Mat,
      Dd b' (cfgX X) ν g = Dbw 1 (cfgX X) ν g' ∧
      (∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → g' x' = 0) ∧ ∀ x', hs (g' x') ≤ 2 * Λ := by
    cases b'
    · exact ⟨g, Dd_false _ _ _, fun x' hx' => hgs x' (by linarith),
        fun x' => by linarith [hgb x', hs_nonneg (g x')]⟩
    · refine ⟨fun z => -Ad (cfgX X ν z) (g (z + unit _ ν)), by rw [Dd_true, Dfw_eq_Dbw T], fun x' hx' => ?_,
        fun x' => ?_⟩
      · have h1 : dinf x' (x' + unit _ ν) ≤ 1 := by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T x' ν
        have h2 := dinf_triangle x' (x' + unit _ ν) y'
        have h3 : (dinf x' y' : ℝ) ≤ 1 + (dinf (x' + unit _ ν) y' : ℝ) := by
          exact_mod_cast (by omega : dinf x' y' ≤ 1 + dinf (x' + unit _ ν) y')
        simp only [hgs (x' + unit _ ν) (by linarith), hAd0, neg_zero]
      · simp only []
        rw [SupportCont.hs_neg]
        exact (H.hs_Ad_fw ν x' _).trans (by linarith [hgb (x' + unit _ ν)])
  have e : Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν g) x =
      (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) g' x := by
    have hD : DbwL T (cfgX X) ν g' = Dbw 1 (cfgX X) ν g' := funext fun z => DbwL_apply T (cfgX X) ν g' z
    rw [hDg, LinearMap.comp_apply, hD]
  rw [e]
  have h := near_src H (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) (y := y) (x := x) hy'
    (by positivity) hblk (by positivity) hg's hg'b
  refine h.trans (le_of_eq ?_)
  unfold NSf; ring

set_option maxHeartbeats 3200000 in
/-- **The source `(∂_𝒟h)T_𝒟λ`** of `λ` supported in `Δ̃(y')`: supported within `2a_{j(y')}` of `y'`, bounded by
`2m₁Λ`. -/
lemma mu_bounds {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1) (b' : Bool) (ν : Fin 4)
    {y' : Site (SequenceAverages.N0 T)} {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ}
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    (∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) →
      hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' (cfgX X) ν lam) x' = 0) ∧
    ∀ x', hs (hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' (cfgX X) ν lam) x') ≤ m1 * (2 * Λ) := by
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := one_le_pow₀ hL1
  cases b'
  · have e2 : ∀ x, hmul (fun x => h (x + sh false ν) - h x) (Tsh false (cfgX X) ν lam) x =
        (((h (x - unit _ ν) - h x : ℝ)) : ℂ) • Ad ((cfgX X).val ⟨x, ν, false⟩) (lam (x - unit _ ν)) := fun x => by
      have e : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
        simp only [sh]; simp [sub_eq_add_neg]
      simp only [hmul, Tsh, e, Bool.false_eq_true, ite_false]
    refine ⟨fun x' hx' => ?_, fun x' => ?_⟩
    · have h1 : dinf x' (x' - unit _ ν) ≤ 1 := by rw [dinf_comm]; exact CoreLean.dinf_sub_unit x' ν
      have h2 := dinf_triangle x' (x' - unit _ ν) y'
      have h3 : (dinf x' y' : ℝ) ≤ 1 + (dinf (x' - unit _ ν) y' : ℝ) := by
        exact_mod_cast (by omega : dinf x' y' ≤ 1 + dinf (x' - unit _ ν) y')
      rw [e2, hsupp _ (by linarith), hAd0, smul_zero]
    · rw [e2]
      have hv : (cfgX X).val ⟨x', ν, false⟩ = (cfgX X ν (x' - unit _ ν))⁻¹ := rfl
      rw [hv]
      exact hs_real_smul_le _ _ (hm1 ν x').2 _
        ((H.hs_Ad_bw ν (x' - unit _ ν) _).trans (by linarith [hbd (x' - unit _ ν)]))
  · have e2 : ∀ x, hmul (fun x => h (x + sh true ν) - h x) (Tsh true (cfgX X) ν lam) x =
        (((h (x + unit _ ν) - h x : ℝ)) : ℂ) • Ad (cfgX X ν x) (lam (x + unit _ ν)) := fun x => by
      have e : x + sh (n := SequenceAverages.N0 T) true ν = x + unit _ ν := by simp only [sh]; simp
      simp only [hmul, Tsh, e, ite_true]
    refine ⟨fun x' hx' => ?_, fun x' => ?_⟩
    · have h1 : dinf x' (x' + unit _ ν) ≤ 1 := by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T x' ν
      have h2 := dinf_triangle x' (x' + unit _ ν) y'
      have h3 : (dinf x' y' : ℝ) ≤ 1 + (dinf (x' + unit _ ν) y' : ℝ) := by
        exact_mod_cast (by omega : dinf x' y' ≤ 1 + dinf (x' + unit _ ν) y')
      rw [e2, hsupp _ (by linarith), hAd0, smul_zero]
    · rw [e2]
      exact hs_real_smul_le _ _ (hm1 ν x').1 _
        ((H.hs_Ad_fw ν x' _).trans (by linarith [hbd (x' + unit _ ν)]))

omit [NeZero N] in
/-- The modulus of `hλ` from those of `λ` and `h`: `Λ_m + m₁a_{j(y')}Λ`. -/
lemma hmul_mod_le_one (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    {y' : Site (SequenceAverages.N0 T)} {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (a b : Site (SequenceAverages.N0 T)) (hab : (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y') :
    hs (hmul h lam a - hmul h lam b) ≤
      (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha0 : (0 : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 a).1
  have hΛ : 0 ≤ Λ := (hs_nonneg _).trans (hbd a)
  set t := (d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y' with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one ha0]; exact hab
  have htb : t ≤ t ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hβ0.le hβ1
    rwa [Real.rpow_one] at this
  have hd : (d1 a b : ℝ) = (T.L : ℝ) ^ (T.toDomSeq).sc y' * t := by rw [ht]; field_simp
  have hlip := LipSteps.lip_of_steps h (fun z μ => (hm1 μ z).1) a b
  have e : hmul h lam a - hmul h lam b = ((h a : ℝ) : ℂ) • (lam a - lam b) + (((h a - h b : ℝ)) : ℂ) • lam b := by
    simp only [hmul]; push_cast; module
  rw [e]
  refine (hs_add_le _ _).trans ?_
  have h1 := hs_real_smul_le (h a) 1 (hh1 a) _ (hmod a b hab)
  have h2 := hs_real_smul_le (h a - h b) (m1 * (d1 a b : ℝ)) hlip _ (hbd b)
  have htβ0 : 0 ≤ t ^ β := Real.rpow_nonneg ht0 β
  calc _ ≤ 1 * (Λm * t ^ β) + m1 * (d1 a b : ℝ) * Λ := add_le_add h1 h2
    _ = Λm * t ^ β + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ * t := by rw [hd]; ring
    _ ≤ Λm * t ^ β + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ * t ^ β := by gcongr
    _ = _ := by ring

omit [NeZero N] in
/-- The cutoff product modulus for exponents up to one half. -/
lemma hmul_mod (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    {y' : Site (SequenceAverages.N0 T)} {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (a b : Site (SequenceAverages.N0 T)) (hab : (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y') :
    hs (hmul h lam a - hmul h lam b) ≤
      (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β :=
  hmul_mod_le_one h hh1 hm1 hβ0 (hβ1.trans (by norm_num)) hbd hmod a b hab

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iii), `|𝒟F𝒟'λ(x)|`**, in the frame, differences of either kinds, for `λ` supported in
`Δ̃(y')`, bounded by `Λ`, with the modulus `Λ_m` at the scale `j(y')` and the exponent `β ≤ 1/2`. -/
theorem sup_DFD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hs (Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h (Dd b' (cfgX X) ν lam)) x) ≤
      (KDV1 T N δ α₁ β Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
        2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (m1 * (2 * Λ)) +
        m1 * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (2 * Λ) +
          Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * NSf T δ *
            (m1 * (2 * Λ)))) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  set U := cfgX X
  set s : Site (SequenceAverages.N0 T) := sh b κ
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hFL : FL T U W ΩD h (Dd b' U ν lam) = hmul h (V1 - V2) := by
    rw [FL_apply, e1, map_sub]
  have hsplit : Dd b U κ (FL T U W ΩD h (Dd b' U ν lam)) x =
      ((h (x + s) : ℝ) : ℂ) • (Dd b U κ V1 x - Dd b U κ V2 x) +
        (((h (x + s) - h x : ℝ)) : ℂ) • (V1 x - V2 x) := by
    rw [hFL, Dd_hmul, Dd_sub]
    rfl
  rw [hsplit]
  -- the sources
  have hf1s : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f1 x' = 0 := fun x' hx' => by
    simp only [f1, hmul, hsupp x' hx', smul_zero]
  have hf1b : ∀ x', hs (f1 x') ≤ Λ := fun x' => (hs_hmul_le h hh1 lam x').trans (hbd x')
  have hf1m := hmul_mod h hh1 hm1 hβ0 hβ1 hbd hmod
  obtain ⟨hmus, hmub⟩ := mu_bounds H h hm1 b' ν hsupp hbd
  have hΛ' : 0 ≤ Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ := by positivity
  have hm2 : 0 ≤ m1 * (2 * Λ) := by positivity
  have bA := sec_v1 H hy hy' hx hΛ hΛ' hβ0 hβ1 hf1s hf1b hf1m b κ b' ν
  have bB := near_grad H hy hy' hx hm2 hmus hmub b κ
  have bC := near_Dstar H hy hy' hx hΛ hf1s hf1b b' ν
  have bD := near_vals H hy hy' hx hm2 hmus hmub
  -- the triangle inequality
  have t1 := hs_real_smul_le (h (x + s)) 1 (hh1 (x + s)) _
    ((RegularAverages.hs_sub_le' _ _).trans (add_le_add bA bB))
  have t2 := hs_real_smul_le (h (x + s) - h x) m1 (hm1_sh h hm1 b κ x) _
    ((RegularAverages.hs_sub_le' _ _).trans (add_le_add bC bD))
  refine (hs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring


set_option maxHeartbeats 3200000 in
/-- **The commutator `K'(h)u` at a site** from the bounds of `u` in the block of the site and of its differences at
the site (`DeltaS_comm_bound`, the transports by `WBound`). -/
theorem commE_site_u {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 m2 m3 : ℝ} (hm1p : 0 ≤ m1)
    (hm3p : 0 ≤ m3) {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    (hm1 : ∀ μ, |h (x + unit _ μ) - h x| ≤ m1 ∧ |h (x - unit _ μ) - h x| ≤ m1)
    (hm2 : ∀ μ, |h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x| ≤ m2)
    (hm3 : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, |h x - h x'| ≤ m3)
    {u : Site (SequenceAverages.N0 T) → Mat} {Gu Vu : ℝ}
    (hg : ∀ μ, hs (Dfw 1 (cfgX X) μ u x) ≤ Gu ∧ hs (Dbw 1 (cfgX X) μ u x) ≤ Gu)
    (hv : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, hs (u x') ≤ Vu) :
    ‖commE T.toDomSeq (cfgX X) W h x u‖ ≤
      4 * (2 * m1 * (Real.sqrt N * Gu) + m2 * (Real.sqrt N * Vu)) +
        ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y))⁻¹ *
          (m3 * (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) * Vu)))) := by
  have hbcx : bc T.toDomSeq x = y := bc_of_mem_blk T.toDomSeq hy hx
  have hscx : (T.toDomSeq).sc x = (T.toDomSeq).sc y := by rw [← hbcx, sc_bc]
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  unfold commE
  refine DeltaS_comm_bound T.toDomSeq (cfgX X) W h u x hm1p hm3p (by positivity) hm1 hm2
    (fun μ => ⟨(norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left (hg μ).1 hsN),
      (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left (hg μ).2 hsN)⟩)
    ((norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left (hv x hx) hsN)) ?_ ?_ ?_
  · intro o ho
    rw [hbcx] at ho ⊢
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    exact hm3 _ (phi_mem (S := T.toDomSeq) _ hjk hlat ho)
  · intro o ho
    rw [hbcx] at ho ⊢
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    have hφ := phi_mem (S := T.toDomSeq) _ hjk hlat ho
    refine (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left ?_ hsN)
    refine ((H.hW y hy x hx _).2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine ((H.hW y hy _ hφ _).1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hv _ hφ
  · rw [hscx, abs_of_nonneg (mul_nonneg (aseq_pos one_pos _ _).le (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (aseq_le_one _ _)

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iii), `|E𝒟'λ(x)|`**, `E = K'(h)G'h`, in the frame, either kind, for `λ` as in `sup_DFD`:
`E𝒟'λ = K'(h)(v₁ - v₂)` with the values of `v₁ - v₂` in the block of `x` (`near_Dstar`, `near_vals`) and its
differences at `x` (`sec_v1`, `near_grad`). -/
theorem sup_EDp {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1) (hm3p : 0 ≤ m3)
    {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    (hm2 : ∀ μ, |h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x| ≤ m2)
    (hm3 : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (b' : Bool) (ν : Fin 4) :
    ‖commE T.toDomSeq (cfgX X) W h x (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h (Dd b' (cfgX X) ν lam)))‖ ≤
      (4 * (2 * m1 * (Real.sqrt N *
          (KDV1 T N δ α₁ β Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
            2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
              (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (m1 * (2 * Λ)))) +
        m2 * (Real.sqrt N *
          (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (2 * Λ) +
            Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * NSf T δ *
              (m1 * (2 * Λ))))) +
      ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y))⁻¹ * (m3 * (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) *
          (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (2 * Λ) +
            Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * NSf T δ *
              (m1 * (2 * Λ)))))))) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  set U := cfgX X
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hV : Gp' T.toDomSeq U W ΩD (hmul h (Dd b' U ν lam)) = V1 - V2 := by rw [e1, map_sub]
  rw [hV]
  have hf1s : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f1 x' = 0 := fun x' hx' => by
    simp only [f1, hmul, hsupp x' hx', smul_zero]
  have hf1b : ∀ x', hs (f1 x') ≤ Λ := fun x' => (hs_hmul_le h hh1 lam x').trans (hbd x')
  have hf1m := hmul_mod h hh1 hm1 hβ0 hβ1 hbd hmod
  obtain ⟨hmus, hmub⟩ := mu_bounds H h hm1 b' ν hsupp hbd
  have hΛ' : 0 ≤ Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ := by positivity
  have hm2' : 0 ≤ m1 * (2 * Λ) := by positivity
  have hgrad : ∀ c : Bool, ∀ μ, hs (Dd c U μ (V1 - V2) x) ≤
      (KDV1 T N δ α₁ β Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) +
        2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (m1 * (2 * Λ))) * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
    intro c μ
    rw [Dd_sub, Pi.sub_apply]
    refine (RegularAverages.hs_sub_le' _ _).trans ((add_le_add
      (sec_v1 H hy hy' hx hΛ hΛ' hβ0 hβ1 hf1s hf1b hf1m c μ b' ν)
      (near_grad H hy hy' hx hm2' hmus hmub c μ)).trans (le_of_eq ?_))
    ring
  have hval : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, hs ((V1 - V2) x') ≤
      (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (T.toDomSeq).sc y * NSf T δ * (2 * Λ) +
        Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * NSf T δ *
          (m1 * (2 * Λ))) * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
    intro x' hx'
    rw [Pi.sub_apply]
    refine (RegularAverages.hs_sub_le' _ _).trans ((add_le_add
      (near_Dstar H hy hy' hx' hΛ hf1s hf1b b' ν)
      (near_vals H hy hy' hx' hm2' hmus hmub)).trans (le_of_eq ?_))
    ring
  have h := commE_site_u H h hm10 hm3p hy hx (fun μ => hm1 μ x) hm2 hm3
    (fun μ => ⟨by rw [← Dd_true]; exact hgrad true μ, by rw [← Dd_false]; exact hgrad false μ⟩) hval
  refine h.trans (le_of_eq ?_)
  ring

end Frame

end WalkLocal
end CoreLean

end
