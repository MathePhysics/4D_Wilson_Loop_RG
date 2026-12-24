module

public import CoreLean.JacReal

@[expose] public section

/-!
# `lem:jacobian-factor`: the number `𝗓_c` and its independence of the gauge

For a linear map `Q` of the matrices and `g ∈ G`, `E(g) = Q Ad_g^{-1} - I` as a map of `𝔤^c`. The number
`-tr log(I + E(g))` does not depend on `g` among the `g ∈ G` with `‖E(g)‖ ≤ 1/4` (`trLog_indep`), by the argument of the
core: with `O = Ad_{gg'^{-1}}`, `I + E(g') = (I + E(g))O`, `‖O - I‖ ≤ 2/3`, `tr log O = 0` (`O` preserves `𝔤`, so
that the number is real, and `exp tr log O = det O = 1`), and `φ(t) = tr log((I + tE)O) - tr log(I + tE)` is continuous
on `[0, 1]` with `e^{φ(t)} = det O = 1`, `φ(0) = 0`; so `φ(1) = 0`.

* `projC`, `res`: a continuous projection onto `𝔤^c` and `res T = π T ι`, the map `T` read on `𝔤^c`, which is
  continuous linear in `T` and is the restriction for the maps which preserve `𝔤^c`;
* `trL_logOne_real`: `tr log(I + T)` is real for a map `T` which preserves `𝔤`.
-/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace JacZ

open RelativeAverage JacLog JacReal

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A continuous projection of the matrices onto `𝔤^c`. -/
def projC : Mat →L[ℂ] VC hG :=
  LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ _ (VC hG).exists_isCompl.choose_spec)

lemma projC_mem (x : VC hG) : projC hG (x : Mat) = x :=
  Submodule.projectionOnto_apply_left _ x

/-- **The map `T` read on `𝔤^c`**: `π T ι`. -/
def res (T : Mat →L[ℂ] Mat) : VC hG →L[ℂ] VC hG := (projC hG).comp (T.comp (VC hG).subtypeL)

lemma res_eq_restrC (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) : res hG T = restrC hG T hT := by
  ext1 x
  apply Subtype.ext
  rw [restrC_apply]
  show ((projC hG (T x) : VC hG) : Mat) = T x
  rw [show T x = ((⟨T x, (GaugeGroup.mem_lieCSubmodule hG).2 (hT x ((GaugeGroup.mem_lieCSubmodule hG).1 x.2))⟩ :
    VC hG) : Mat) from rfl, projC_mem]

/-- `T ↦ res T` as a continuous linear map. -/
def resL : (Mat →L[ℂ] Mat) →L[ℂ] (VC hG →L[ℂ] VC hG) :=
  LinearMap.toContinuousLinearMap
    { toFun := res hG
      map_add' := fun S T => by ext1 x; simp [res]
      map_smul' := fun c T => by ext1 x; simp [res] }

lemma resL_apply (T : Mat →L[ℂ] Mat) : resL hG T = res hG T := rfl

lemma res_mul (S T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) : res hG (S * T) = res hG S * res hG T := by
  ext1 x
  rw [res_eq_restrC hG T hT]
  show projC hG (S (T x)) = projC hG (S ((restrC hG T hT x : VC hG) : Mat))
  rfl

lemma res_one : res hG (1 : Mat →L[ℂ] Mat) = 1 := by
  rw [res_eq_restrC hG 1 fun X hX => hX]
  ext1 x; rfl

lemma res_sub (S T : Mat →L[ℂ] Mat) : res hG (S - T) = res hG S - res hG T := by
  simp only [← resL_apply, map_sub]

lemma res_pow (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) (n : ℕ) : res hG (T ^ n) = res hG T ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, res_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, res_mul hG _ _ hT, ih]

lemma pow_pres {s : Set Mat} (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ s, T X ∈ s) (n : ℕ) : ∀ X ∈ s, (T ^ n) X ∈ s := by
  induction n with
  | zero => intro X hX; simpa using hX
  | succ n ih => intro X hX; rw [pow_succ, mul_apply_eq_comp]; exact ih _ (hT X hX)

/-- **`tr log(I + T)` is real for a map `T` which preserves `𝔤`.** -/
theorem trL_logOne_real (S : Mat →L[ℂ] Mat) (hS : ∀ X ∈ G.lieC, S X ∈ G.lieC) (hSr : ∀ A ∈ G.lie, S A ∈ G.lie)
    (h : ‖res hG S‖ < 1) : ∃ r : ℝ, trL (logOne (res hG S)) = r := by
  have hs := summable_logOne h
  have hterm : ∀ m : ℕ, trL (logCoeff m • res hG S ^ (m + 1)) =
      (((-1) ^ m / (m + 1) * LinearMap.trace ℝ (VR hG) (restrR hG (S ^ (m + 1)) (pow_pres S hSr (m + 1))) : ℝ) : ℂ) :=
    fun m => by
      rw [map_smul, ← res_pow hG S hS, res_eq_restrC hG _ (pow_pres S hS (m + 1)), trL_apply,
        trace_restrC hG _ _ (pow_pres S hSr (m + 1)), logCoeff, smul_eq_mul]
      push_cast; ring
  refine ⟨∑' m : ℕ, (-1) ^ m / (m + 1) * LinearMap.trace ℝ (VR hG) (restrR hG (S ^ (m + 1)) (pow_pres S hSr (m + 1))),
    ?_⟩
  rw [logOne, trL.map_tsum hs, Complex.ofReal_tsum]
  exact tsum_congr hterm

/-- `Ad_g` read on `𝔤^c`. -/
def adV (g : GLN) : VC hG →L[ℂ] VC hG := res hG (AdL g)

lemma AdL_mul (a b : GLN) : AdL a * AdL b = AdL (a * b) := by
  ext1 X; simp only [mul_apply_eq_comp, AdL_apply, Ad_mul]

lemma norm_adV_le {g : GLN} (hg : g ∈ G.carrier) : ‖adV hG g‖ ≤ 1 := by
  rw [adV, res_eq_restrC hG _ fun X hX => G.Ad_mem_lieC_of_mem hg hX]
  refine (norm_restrC_le hG _ _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_)
  rw [AdL_apply, G.opNorm_Ad hg, one_mul]

/-- **`tr log Ad_h = 0`** for `h ∈ G` with `‖Ad_h - I‖ < 1` on `𝔤^c`: the number is real and its exponential is
`det Ad_h = 1`. -/
theorem trL_logOne_adV (hconn : IsConnected (G.carrier : Set GLN)) {h : GLN} (hh : h ∈ G.carrier)
    (hn : ‖adV hG h - 1‖ < 1) : trL (logOne (adV hG h - 1)) = 0 := by
  have hS : ∀ X ∈ G.lieC, (AdL h - 1) X ∈ G.lieC := fun X hX => by
    simp only [sub_apply, AdL_apply, one_apply_eq_self]
    exact (G.lieCSubmodule hG).sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (G.Ad_mem_lieC_of_mem hh hX))
      ((GaugeGroup.mem_lieCSubmodule hG).2 hX)
  have hSr : ∀ A ∈ G.lie, (AdL h - 1) A ∈ G.lie := fun A hA => by
    simp only [sub_apply, AdL_apply, one_apply_eq_self]
    exact hG.sub_mem (G.Ad_mem_lie hh hA) hA
  have he : adV hG h - 1 = res hG (AdL h - 1) := by rw [adV, res_sub, res_one]
  rw [he] at hn ⊢
  obtain ⟨r, hr⟩ := trL_logOne_real hG _ hS hSr hn
  have hdet := exp_trL_logOne hn
  have hdet1 : detL (1 + res hG (AdL h - 1)) = 1 := by
    rw [← he, show (1 : VC hG →L[ℂ] VC hG) + (adV hG h - 1) = adV hG h by abel, adV,
      res_eq_restrC hG _ (fun X hX => (G.Ad_mem_lieC_of_mem hh hX : AdL h X ∈ G.lieC))]
    exact det_restrC_Ad hG hconn hh
  rw [hdet1, hr, ← Complex.ofReal_exp] at hdet
  have hr0 : r = 0 := by
    have : Real.exp r = 1 := by exact_mod_cast hdet
    simpa using this
  rw [hr, hr0, Complex.ofReal_zero]

/-- **`E(g) = Q Ad_g^{-1} - I`** read on `𝔤^c`. -/
def Emap (Q : Mat →L[ℂ] Mat) (g : GLN) : VC hG →L[ℂ] VC hG := res hG (Q * AdL g⁻¹) - 1

lemma norm_pow_le_one_pow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V →L[ℂ] V) (n : ℕ) :
    ‖x ^ n‖ ≤ ‖x‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' x hn

/-- `‖(I + E)^{-1}‖ ≤ 4/3` for `‖E‖ ≤ 1/4`. -/
lemma norm_inverse_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {E : V →L[ℂ] V}
    (hE : ‖E‖ ≤ 1 / 4) : ‖Ring.inverse (1 + E)‖ ≤ 4 / 3 := by
  have hn : ‖-E‖ < 1 := by rw [norm_neg]; linarith
  rw [← sub_neg_eq_add, ← geom_series_eq_inverse (-E) hn]
  have hb : ∀ n, ‖(-E) ^ n‖ ≤ (1 / 4 : ℝ) ^ n := fun n =>
    (norm_pow_le_one_pow _ n).trans (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_neg]; exact hE) n)
  have hs := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine (tsum_of_norm_bounded hs hb).trans (le_of_eq ?_)
  norm_num


section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The continuity argument of `lem:jacobian-factor`(i)**: if `‖E‖, ‖E'‖ ≤ 1/4`, `I + E' = (I + E)O` with `‖O‖ ≤ 1`
and `tr log O = 0`, then `tr log(I + E) = tr log(I + E')`. -/
theorem trL_logOne_eq_of_mul {E E' O : V →L[ℂ] V} (hE : ‖E‖ ≤ 1 / 4) (hE' : ‖E'‖ ≤ 1 / 4)
    (hkey : 1 + E' = (1 + E) * O) (hO1 : ‖O‖ ≤ 1)
    (hlogO' : ‖O - 1‖ < 1 → trL (logOne (O - 1)) = 0) : trL (logOne E) = trL (logOne E') := by
  have hEn : ‖E‖ < 1 := by linarith
  have hunit : IsUnit (1 + E) := isUnit_one_add hEn
  have hOm1 : O - 1 = Ring.inverse (1 + E) * (E' - E) := by
    have : (1 + E) * (O - 1) = E' - E := by
      have e3 : (1 + E) * (O - 1) = (1 + E) * O - (1 + E) := by
        rw [mul_sub_one]
      rw [e3, ← hkey]; abel
    rw [← this, ← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]
  have hOn : ‖O - 1‖ ≤ 2 / 3 := by
    rw [hOm1]
    have hd : ‖E' - E‖ ≤ 1 / 2 := (norm_sub_le E' E).trans (by linarith)
    calc ‖Ring.inverse (1 + E) * (E' - E)‖ ≤ ‖Ring.inverse (1 + E)‖ * ‖E' - E‖ := norm_mul_le _ _
      _ ≤ 4 / 3 * (1 / 2) := mul_le_mul (norm_inverse_le hE) hd (norm_nonneg _) (by norm_num)
      _ = 2 / 3 := by norm_num
  have hlogO : trL (logOne (O - 1)) = 0 := hlogO' (by linarith)
  have hdetO : detL O = 1 := by
    have h := exp_trL_logOne (show ‖O - 1‖ < 1 by linarith)
    rw [hlogO, Complex.exp_zero, show (1 : V →L[ℂ] V) + (O - 1) = O by abel] at h
    exact h.symm
  -- the path `t ↦ (I + tE)O`
  set X : ℝ → V →L[ℂ] V := fun t => (1 + (t : ℂ) • E) * O - 1 with hX
  have hXn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X t‖ < 1 := fun t ht => by
    have e : X t = (O - 1) + ((t : ℂ) • E) * O := by
      show (1 + (t : ℂ) • E) * O - 1 = _
      rw [add_mul, one_mul]; abel
    rw [e]
    have htn : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    calc ‖(O - 1) + ((t : ℂ) • E) * O‖ ≤ ‖O - 1‖ + ‖(t : ℂ) • E‖ * ‖O‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 2 / 3 + (1 * (1 / 4)) * 1 := by
          rw [norm_smul]
          gcongr
      _ < 1 := by norm_num
  have htE : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) • E‖ < 1 := fun t ht => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg E]
  set φ : ℝ → ℂ := fun t => trL (logOne (X t)) - trL (logOne ((t : ℂ) • E)) with hφ
  have hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (φ t) = 1 := fun t ht => by
    have ha := exp_trL_logOne (hXn t ht)
    have hb := exp_trL_logOne (htE t ht)
    rw [show (1 : V →L[ℂ] V) + X t = (1 + (t : ℂ) • E) * O from add_sub_cancel _ _, detL_mul, hdetO,
      mul_one] at ha
    rw [hφ, Complex.exp_sub, ha, hb, div_self]
    rw [← hb]; exact Complex.exp_ne_zero _
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => by
    have hXc : Continuous X := by
      rw [hX]
      exact (continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)).mul continuous_const
        |>.sub continuous_const
    have hEc : Continuous fun t : ℝ => (t : ℂ) • E := (Complex.continuous_ofReal).smul continuous_const
    have h1 : ContinuousAt (fun t => trL (logOne (X t))) t :=
      trL.continuous.continuousAt.comp (ContinuousAt.comp (g := logOne) (f := X)
        (analyticAt_logOne (hXn t ht)).continuousAt hXc.continuousAt)
    have h2 : ContinuousAt (fun t : ℝ => trL (logOne ((t : ℂ) • E))) t :=
      trL.continuous.continuousAt.comp (ContinuousAt.comp (g := logOne) (f := fun t : ℝ => (t : ℂ) • E)
        (analyticAt_logOne (htE t ht)).continuousAt hEc.continuousAt)
    exact (h1.sub h2).continuousWithinAt
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, hX, Complex.ofReal_zero, zero_smul, add_zero, one_mul, hlogO, logOne_zero, map_zero, sub_zero]
  have him : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, (φ t).im = 2 * Real.pi * n := fun t ht => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp t ht)
    refine ⟨n, ?_⟩
    rw [hn]
    simp [Complex.mul_im]
    ring
  have hψ : ContinuousOn (fun t => (φ t).im) (Set.Icc 0 1) := Complex.continuous_im.comp_continuousOn hcont
  have hφ1 : φ 1 = 0 := by
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.1 (hexp 1 ⟨zero_le_one, le_rfl⟩)
    have hpi := Real.pi_pos
    rcases lt_trichotomy n1 0 with hlt | heq | hgt
    · exfalso
      have h1im : (φ 1).im = 2 * Real.pi * n1 := by rw [hn1]; simp [Complex.mul_im]; ring
      have hle : (n1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmem : -Real.pi ∈ Set.Icc ((φ 1).im) ((φ 0).im) := by
        rw [h1im, hφ0, Complex.zero_im]; constructor <;> nlinarith
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' zero_le_one hψ hmem
      obtain ⟨m, hm⟩ := him t ht
      rw [show (φ t).im = _ from htv] at hm
      have : (2 * m : ℝ) = -1 := by nlinarith
      have : (2 * m : ℤ) = -1 := by exact_mod_cast this
      omega
    · rw [hn1, heq]; simp
    · exfalso
      have h1im : (φ 1).im = 2 * Real.pi * n1 := by rw [hn1]; simp [Complex.mul_im]; ring
      have hle : (1 : ℝ) ≤ n1 := by exact_mod_cast hgt
      have hmem : Real.pi ∈ Set.Icc ((φ 0).im) ((φ 1).im) := by
        rw [h1im, hφ0, Complex.zero_im]; constructor <;> nlinarith
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hψ hmem
      obtain ⟨m, hm⟩ := him t ht
      rw [show (φ t).im = _ from htv] at hm
      have : (2 * m : ℝ) = 1 := by nlinarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
  have hX1 : X 1 = E' := by
    show (1 + ((1 : ℝ) : ℂ) • E) * O - 1 = E'
    rw [Complex.ofReal_one, one_smul, ← hkey]; abel
  rw [hφ] at hφ1
  simp only [hX1, Complex.ofReal_one, one_smul] at hφ1
  exact (sub_eq_zero.1 hφ1).symm

end Generic

/-- **The independence of the gauge** (`lem:jacobian-factor`(i)): for `g, g' ∈ G` with `‖E(g)‖, ‖E(g')‖ ≤ 1/4`,
`tr log(I + E(g)) = tr log(I + E(g'))` (see the module documentation). -/
theorem trLog_indep (hconn : IsConnected (G.carrier : Set GLN)) (Q : Mat →L[ℂ] Mat)
    {g g' : GLN} (hg : g ∈ G.carrier) (hg' : g' ∈ G.carrier) (hE : ‖Emap hG Q g‖ ≤ 1 / 4)
    (hE' : ‖Emap hG Q g'‖ ≤ 1 / 4) : trL (logOne (Emap hG Q g)) = trL (logOne (Emap hG Q g')) := by
  have hh : g * g'⁻¹ ∈ G.carrier := G.carrier.mul_mem hg (G.carrier.inv_mem hg')
  have hpres : ∀ X ∈ G.lieC, AdL (g * g'⁻¹) X ∈ G.lieC := fun X hX => G.Ad_mem_lieC_of_mem hh hX
  have h1E : 1 + Emap hG Q g = res hG (Q * AdL g⁻¹) := by rw [Emap]; abel
  have hkey : 1 + Emap hG Q g' = (1 + Emap hG Q g) * adV hG (g * g'⁻¹) := by
    have e1 : 1 + Emap hG Q g' = res hG (Q * AdL g'⁻¹) := by rw [Emap]; abel
    have e2 : Q * AdL g'⁻¹ = Q * AdL g⁻¹ * AdL (g * g'⁻¹) := by
      rw [mul_assoc, AdL_mul, inv_mul_cancel_left]
    rw [e1, e2, res_mul hG _ _ hpres, ← h1E]
    rfl
  exact trL_logOne_eq_of_mul hE hE' hkey (norm_adV_le hG hh) fun hn => trL_logOne_adV hG hconn hh hn

end JacZ
end CoreLean

end
