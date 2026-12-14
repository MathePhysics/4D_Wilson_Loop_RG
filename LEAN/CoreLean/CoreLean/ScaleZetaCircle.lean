import CoreLean.ScaleZetaLine

/-! # `lem:scale-partition`(iv): the one-dimensional factors on the circle

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "At a point at most `2⁴` cubes at scale `m`
have a function which does not vanish in every neighbourhood of the point, an open interval of the length `⅔Ma_m`
containing at most two points of a lattice of the spacing `Ma_m`". Here this is done coordinate by coordinate: on
the circle of the length `p = qs`, `q ⩾ 2`, the factors `ψ_j(t) = ζ₀(rep(t − c_j)/s)`, `c_j = s(j + ½)`, of the
functions `ζ^{(m)}_□` (`s = Ma_m`).

* `rep_of_mem`: `rep(x) = x` for `x ∈ [−p/2, p/2)`;
* `zeta0_rep_shift`: for `|u| ⩽ s/3`, `ζ₀(rep(z + u)/s) = ζ₀((rep z + u)/s)` (where the representative wraps around the
  circle both vanish, `p ⩾ 2s`);
* `active_card`: at most two `j` have `|rep(t − c_j)| < s`;
* `psi_sum_step`, `psi_sum_d2`: `Σ_j|ψ_j(t + u) − ψ_j(t)| ⩽ (2K₁ + 6)|u|/s` for every `u`, and, for `|ε| ⩽ s/6`,
  `Σ_j|ψ_j(t + δ + ε) − ψ_j(t + δ) − ψ_j(t + ε) + ψ_j(t)| ⩽ (2K₂ + 24K₁)|ε||δ|/s²`. -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

variable {p : ℝ} [Fact (0 < p)]

/-- `rep(x) = x` for `x ∈ [−p/2, p/2)`. -/
theorem rep_of_mem {x : ℝ} (h1 : -(p / 2) ≤ x) (h2 : x < p / 2) : rep p (x : AddCircle p) = x := by
  have hp : 0 < p := Fact.out
  obtain ⟨n, hn⟩ := rep_coe p x
  obtain ⟨r1, r2⟩ := rep_mem p (x : AddCircle p)
  rw [hn] at r1 r2
  have a1 : (n : ℝ) * p < p := by linarith
  have a2 : -p < (n : ℝ) * p := by linarith
  have b1 : (n : ℝ) < 1 := by nlinarith
  have b2 : (-1 : ℝ) < n := by nlinarith
  have c1 : n < 1 := by exact_mod_cast b1
  have c2 : -1 < n := by exact_mod_cast b2
  have : n = 0 := by omega
  rw [hn, this]; simp

/-- **The local lift** (see the module documentation). -/
theorem zeta0_rep_shift {s : ℝ} (hs : 0 < s) (hp : 2 * s ≤ p) (z : AddCircle p) {u : ℝ} (hu : |u| ≤ s / 3) :
    zeta0 (rep p (z + (u : AddCircle p)) / s) = zeta0 ((rep p z + u) / s) := by
  obtain ⟨r1, r2⟩ := rep_mem p z
  rw [abs_le] at hu
  have hz : z + (u : AddCircle p) = ((rep p z + u : ℝ) : AddCircle p) := by
    rw [AddCircle.coe_add, coe_rep]
  rw [hz]
  by_cases hA : -(p / 2) ≤ rep p z + u ∧ rep p z + u < p / 2
  · rw [rep_of_mem hA.1 hA.2]
  · rcases not_and_or.1 hA with hB | hB
    · -- `rep z + u < −p/2`: the representative is `rep z + u + p`
      push Not at hB
      have e : ((rep p z + u : ℝ) : AddCircle p) = ((rep p z + u + p : ℝ) : AddCircle p) :=
        (AddCircle.coe_add_period p (rep p z + u)).symm
      rw [e, rep_of_mem (by linarith) (by linarith)]
      rw [zeta0_eq_zero, zeta0_eq_zero]
      · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, abs_of_neg (by linarith)]; linarith
      · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, abs_of_pos (by linarith)]; linarith
    · -- `rep z + u ⩾ p/2`: the representative is `rep z + u − p`
      push Not at hB
      have e : ((rep p z + u : ℝ) : AddCircle p) = ((rep p z + u - p : ℝ) : AddCircle p) := by
        rw [← AddCircle.coe_add_period p (rep p z + u - p), sub_add_cancel]
      rw [e, rep_of_mem (by linarith) (by linarith)]
      rw [zeta0_eq_zero, zeta0_eq_zero]
      · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, abs_of_pos (by linarith)]; linarith
      · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, abs_of_neg (by linarith)]; linarith

/-- The factor of the corner index `j`. -/
def psiF (p s : ℝ) [Fact (0 < p)] {q : ℕ} (j : Fin q) (t : AddCircle p) : ℝ :=
  zeta0 (rep p (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p)) / s)

/-- The local step of a factor: `|ψ_j(t + u) − ψ_j(t)| ⩽ K₁|u|/s` for `|u| ⩽ s/3`, and the factor is active
(`|rep(t − c_j)| < s`) if the difference does not vanish. -/
theorem psiF_step {s K₁ : ℝ} (hs : 0 < s) (hp : 2 * s ≤ p) (hK₁ : ∀ a b : ℝ, |zeta0 a - zeta0 b| ≤ K₁ * |a - b|)
    {q : ℕ} (j : Fin q) (t : AddCircle p) {u : ℝ} (hu : |u| ≤ s / 3) :
    |psiF p s j (t + (u : AddCircle p)) - psiF p s j t| ≤ K₁ * |u| / s ∧
      (psiF p s j (t + (u : AddCircle p)) - psiF p s j t ≠ 0 →
        |rep p (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p))| < s) := by
  set z := t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p) with hzd
  have e1 : psiF p s j (t + (u : AddCircle p)) = zeta0 ((rep p z + u) / s) := by
    unfold psiF
    rw [show t + (u : AddCircle p) - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p) = z + (u : AddCircle p) by
      rw [hzd]; abel]
    exact zeta0_rep_shift hs hp z hu
  have e0 : psiF p s j t = zeta0 (rep p z / s) := rfl
  rw [e1, e0]
  refine ⟨?_, fun hne => ?_⟩
  · refine (hK₁ _ _).trans (le_of_eq ?_)
    rw [show (rep p z + u) / s - rep p z / s = u / s by ring, abs_div, abs_of_pos hs]; ring
  · by_contra hge; push Not at hge
    apply hne
    rw [abs_le] at hu
    rw [zeta0_eq_zero, zeta0_eq_zero, sub_self]
    · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith
    · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
      rcases le_or_gt 0 (rep p z) with h0 | h0
      · rw [abs_of_nonneg h0] at hge; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h0] at hge; rw [abs_of_neg (by linarith)]; linarith

/-- The local second difference of a factor: for `|δ|, |ε| ⩽ s/6`,
`|ψ_j(t + δ + ε) − ψ_j(t + δ) − ψ_j(t + ε) + ψ_j(t)| ⩽ K₂|ε||δ|/s²`, and the factor is active if it does not
vanish. -/
theorem psiF_d2 {s K₂ : ℝ} (hs : 0 < s) (hp : 2 * s ≤ p)
    (hK₂ : ∀ a b e : ℝ, |zeta0 (a + e) - zeta0 a - (zeta0 (b + e) - zeta0 b)| ≤ K₂ * |e| * |a - b|)
    {q : ℕ} (j : Fin q) (t : AddCircle p) {δ ε : ℝ} (hδ : |δ| ≤ s / 6) (hε : |ε| ≤ s / 6) :
    |psiF p s j (t + (δ : AddCircle p) + (ε : AddCircle p)) - psiF p s j (t + (δ : AddCircle p)) -
        (psiF p s j (t + (ε : AddCircle p)) - psiF p s j t)| ≤ K₂ * |ε| * |δ| / s ^ 2 ∧
      (psiF p s j (t + (δ : AddCircle p) + (ε : AddCircle p)) - psiF p s j (t + (δ : AddCircle p)) -
          (psiF p s j (t + (ε : AddCircle p)) - psiF p s j t) ≠ 0 →
        |rep p (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p))| < s) := by
  set z := t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p) with hzd
  have hval : ∀ u : ℝ, |u| ≤ s / 3 → psiF p s j (t + (u : AddCircle p)) = zeta0 ((rep p z + u) / s) := fun u hu => by
    unfold psiF
    rw [show t + (u : AddCircle p) - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle p) = z + (u : AddCircle p) by
      rw [hzd]; abel]
    exact zeta0_rep_shift hs hp z hu
  have hδ3 : |δ| ≤ s / 3 := by linarith
  have hε3 : |ε| ≤ s / 3 := by linarith
  have hδε : |δ + ε| ≤ s / 3 := (abs_add_le δ ε).trans (by linarith)
  have e3 : t + (δ : AddCircle p) + (ε : AddCircle p) = t + ((δ + ε : ℝ) : AddCircle p) := by
    rw [AddCircle.coe_add, add_assoc]
  have e0 : psiF p s j t = zeta0 ((rep p z + 0) / s) := by rw [add_zero]; rfl
  rw [e3, hval _ hδε, hval _ hδ3, hval _ hε3, e0]
  refine ⟨?_, fun hne => ?_⟩
  · have h := hK₂ ((rep p z + δ) / s) ((rep p z + 0) / s) (ε / s)
    rw [show (rep p z + δ) / s + ε / s = (rep p z + (δ + ε)) / s by ring,
      show (rep p z + 0) / s + ε / s = (rep p z + ε) / s by ring,
      show (rep p z + δ) / s - (rep p z + 0) / s = δ / s by ring] at h
    refine h.trans (le_of_eq ?_)
    rw [abs_div, abs_div, abs_of_pos hs]; field_simp
  · by_contra hge; push Not at hge
    apply hne
    have hz : ∀ u : ℝ, |u| ≤ s / 3 → zeta0 ((rep p z + u) / s) = 0 := fun u hu => by
      rw [abs_le] at hu
      refine zeta0_eq_zero ?_
      rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
      rcases le_or_gt 0 (rep p z) with h0 | h0
      · rw [abs_of_nonneg h0] at hge; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h0] at hge; rw [abs_of_neg (by linarith)]; linarith
    rw [hz _ hδε, hz _ hδ3, hz _ hε3, hz 0 (by rw [abs_zero]; positivity)]; ring

/-- **At most two factors are active at a point.** -/
theorem active_card {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (t : AddCircle ((q : ℝ) * s)) :
    (Finset.univ.filter fun j : Fin q =>
      |rep ((q : ℝ) * s) (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))| < s).card ≤ 2 := by
  set r : Fin q → ℝ := fun j => rep ((q : ℝ) * s) (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))
    with hr
  -- two distinct active indices have representatives at the distance `s`
  have hpair : ∀ a b : Fin q, a ≠ b → |r a| < s → |r b| < s → |r a - r b| = s := fun a b hab ha hb => by
    have hc : (((r a - r b - s * ((b : ℕ) - (a : ℕ) : ℝ)) : ℝ) : AddCircle ((q : ℝ) * s)) = 0 := by
      simp only [hr, AddCircle.coe_sub, coe_rep]
      rw [show ((s * ((b : ℕ) - (a : ℕ) : ℝ) : ℝ) : AddCircle ((q : ℝ) * s)) =
        ((s * ((b : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) - ((s * ((a : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s))
        by rw [← AddCircle.coe_sub]; congr 1; ring]
      abel
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 hc
    rw [zsmul_eq_mul] at hn
    set m : ℤ := ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) + n * q with hm
    have hme : r a - r b = (m : ℝ) * s := by
      rw [hm]; push_cast; linarith
    have hlt : |(m : ℝ)| < 2 := by
      have h1 : |r a - r b| < 2 * s := (abs_sub _ _).trans_lt (by linarith)
      rw [hme, abs_mul, abs_of_pos hs] at h1
      nlinarith
    have hm1 : -2 < m ∧ m < 2 := by
      rw [abs_lt] at hlt
      exact ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    have hm0 : m ≠ 0 := by
      intro h0
      have ha' := a.2; have hb' := b.2
      have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      rw [hm] at h0
      have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : n * (q : ℤ) ≤ -q := by nlinarith
        omega
      · subst hn0; omega
      · have : (q : ℤ) ≤ n * (q : ℤ) := by nlinarith
        omega
    have hm' : m = 1 ∨ m = -1 := by omega
    rw [hme]
    rcases hm' with h | h <;> rw [h] <;> simp [abs_of_pos hs]
  by_contra hcard
  push Not at hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have e1 := hpair a b hab ha hb
  have e2 := hpair a c hac ha hc
  have e3 := hpair b c hbc hb hc
  rcases abs_eq hs.le |>.1 e1 with x1 | x1 <;> rcases abs_eq hs.le |>.1 e2 with x2 | x2 <;>
    rcases abs_eq hs.le |>.1 e3 with x3 | x3 <;> linarith

/-- `Σ_jψ_j = 1` at every point of the circle. -/
theorem psiF_sum {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (t : AddCircle ((q : ℝ) * s)) :
    ∑ j : Fin q, psiF ((q : ℝ) * s) s j t = 1 := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  have e : ∀ j : Fin q, psiF ((q : ℝ) * s) s j (t₀ : AddCircle ((q : ℝ) * s)) =
      zeta0 (rep ((q : ℝ) * s) ((t₀ - s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) / s) := fun j => by
    unfold psiF; rw [AddCircle.coe_sub]
  simp only [e]
  exact zeta0_circle hq hs t₀

lemma psiF_nonneg (p s : ℝ) [Fact (0 < p)] {q : ℕ} (j : Fin q) (t : AddCircle p) : 0 ≤ psiF p s j t :=
  zeta0_nonneg _

lemma psiF_le_one (p s : ℝ) [Fact (0 < p)] {q : ℕ} (j : Fin q) (t : AddCircle p) : psiF p s j t ≤ 1 :=
  zeta0_le_one _

/-- A sum over the factors of terms which vanish at the inactive ones is at most twice a bound of the terms. -/
lemma sum_active_le {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (t : AddCircle ((q : ℝ) * s))
    (f : Fin q → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B)
    (hact : ∀ j, f j ≠ 0 → |rep ((q : ℝ) * s) (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))| < s) :
    ∑ j, |f j| ≤ 2 * B := by
  classical
  set A := Finset.univ.filter fun j : Fin q =>
    |rep ((q : ℝ) * s) (t - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))| < s with hA
  have hsub : ∑ j, |f j| = ∑ j ∈ A, |f j| := by
    refine (Finset.sum_subset (Finset.subset_univ A) fun j _ hj => ?_).symm
    by_contra hne
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hact j fun h0 => hne (by rw [h0, abs_zero])⟩)
  rw [hsub]
  calc ∑ j ∈ A, |f j| ≤ ∑ _j ∈ A, B := Finset.sum_le_sum fun j _ => hf j
    _ = A.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * B := by
        have := active_card hq hs t
        have hc : (A.card : ℝ) ≤ 2 := by exact_mod_cast this
        nlinarith

/-- **The steps of the factors**: `Σ_j|ψ_j(t + u) − ψ_j(t)| ⩽ (2K₁ + 6)|u|/s`. -/
theorem psi_sum_step {q : ℕ} (hq : 2 ≤ q) {s K₁ : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (hK₁0 : 0 ≤ K₁)
    (hK₁ : ∀ a b : ℝ, |zeta0 a - zeta0 b| ≤ K₁ * |a - b|) (t : AddCircle ((q : ℝ) * s)) (u : ℝ) :
    ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (t + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j t| ≤
      (2 * K₁ + 6) * |u| / s := by
  have hp : 2 * s ≤ (q : ℝ) * s := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  by_cases hu : |u| ≤ s / 3
  · refine (sum_active_le hq hs t _ (by positivity) (fun j => (psiF_step hs hp hK₁ j t hu).1)
      fun j hj => (psiF_step hs hp hK₁ j t hu).2 hj).trans ?_
    have : 0 ≤ |u| / s := by positivity
    rw [show 2 * (K₁ * |u| / s) = 2 * K₁ * (|u| / s) by ring, show (2 * K₁ + 6) * |u| / s = (2 * K₁ + 6) * (|u| / s)
      by ring]
    nlinarith
  · push Not at hu
    have h2 : ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (t + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j t| ≤ 2 := by
      calc _ ≤ ∑ j : Fin q, (psiF ((q : ℝ) * s) s j (t + (u : AddCircle ((q : ℝ) * s))) + psiF ((q : ℝ) * s) s j t) :=
            Finset.sum_le_sum fun j _ => by
              have := psiF_nonneg ((q : ℝ) * s) s j (t + (u : AddCircle ((q : ℝ) * s)))
              have := psiF_nonneg ((q : ℝ) * s) s j t
              rw [abs_le]; constructor <;> linarith
        _ = 2 := by rw [Finset.sum_add_distrib, psiF_sum hq hs, psiF_sum hq hs]; norm_num
    refine h2.trans ?_
    rw [le_div_iff₀ hs]
    nlinarith

/-- **The second differences of the factors**: for `|ε| ⩽ s/6`,
`Σ_j|ψ_j(t + δ + ε) − ψ_j(t + δ) − ψ_j(t + ε) + ψ_j(t)| ⩽ (2K₂ + 24K₁ + 72)|ε||δ|/s²`. -/
theorem psi_sum_d2 {q : ℕ} (hq : 2 ≤ q) {s K₁ K₂ : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (hK₁0 : 0 ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hK₁ : ∀ a b : ℝ, |zeta0 a - zeta0 b| ≤ K₁ * |a - b|)
    (hK₂ : ∀ a b e : ℝ, |zeta0 (a + e) - zeta0 a - (zeta0 (b + e) - zeta0 b)| ≤ K₂ * |e| * |a - b|)
    (t : AddCircle ((q : ℝ) * s)) (δ ε : ℝ) (hε : |ε| ≤ s / 6) :
    ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s)) + (ε : AddCircle ((q : ℝ) * s))) -
        psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s))) -
        (psiF ((q : ℝ) * s) s j (t + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j t)| ≤
      (2 * K₂ + 24 * K₁ + 72) * |ε| * |δ| / s ^ 2 := by
  have hp : 2 * s ≤ (q : ℝ) * s := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hw : 0 ≤ |ε| * |δ| / s ^ 2 := by positivity
  by_cases hδ : |δ| ≤ s / 6
  · refine (sum_active_le hq hs t _ (by positivity) (fun j => (psiF_d2 hs hp hK₂ j t hδ hε).1)
      fun j hj => (psiF_d2 hs hp hK₂ j t hδ hε).2 hj).trans ?_
    rw [show 2 * (K₂ * |ε| * |δ| / s ^ 2) = 2 * K₂ * (|ε| * |δ| / s ^ 2) by ring,
      show (2 * K₂ + 24 * K₁ + 72) * |ε| * |δ| / s ^ 2 = (2 * K₂ + 24 * K₁ + 72) * (|ε| * |δ| / s ^ 2) by ring]
    nlinarith
  · push Not at hδ
    have hε3 : |ε| ≤ s / 3 := by linarith
    have a1 := psi_sum_step hq hs hK₁0 hK₁ (t + (δ : AddCircle ((q : ℝ) * s))) ε
    have a2 := psi_sum_step hq hs hK₁0 hK₁ t ε
    have hsplit : ∀ j : Fin q, |psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s)) + (ε : AddCircle ((q : ℝ) * s))) -
        psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s))) -
        (psiF ((q : ℝ) * s) s j (t + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j t)| ≤
        |psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s)) + (ε : AddCircle ((q : ℝ) * s))) -
          psiF ((q : ℝ) * s) s j (t + (δ : AddCircle ((q : ℝ) * s)))| +
        |psiF ((q : ℝ) * s) s j (t + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j t| := fun j =>
      abs_sub _ _
    refine (Finset.sum_le_sum fun j _ => hsplit j).trans ?_
    rw [Finset.sum_add_distrib]
    have hsum : (2 * K₁ + 6) * |ε| / s + (2 * K₁ + 6) * |ε| / s ≤ (2 * K₂ + 24 * K₁ + 72) * |ε| * |δ| / s ^ 2 := by
      have h6 : 1 ≤ 6 * |δ| / s := by rw [le_div_iff₀ hs]; linarith
      have he : 0 ≤ |ε| / s := by positivity
      have e1 : (2 * K₁ + 6) * |ε| / s + (2 * K₁ + 6) * |ε| / s = (4 * K₁ + 12) * (|ε| / s) := by ring
      have e2 : (2 * K₂ + 24 * K₁ + 72) * |ε| * |δ| / s ^ 2 = (2 * K₂ + 24 * K₁ + 72) * (|ε| / s) * (|δ| / s) := by
        field_simp
      rw [e1, e2]
      have h6' : 1 ≤ 6 * (|δ| / s) := by rw [← mul_div_assoc]; exact h6
      have hy : 0 ≤ |δ| / s := by positivity
      have m1 : (4 * K₁ + 12) * (|ε| / s) ≤ (4 * K₁ + 12) * (|ε| / s) * (6 * (|δ| / s)) := by
        have := mul_le_mul_of_nonneg_left h6' (show 0 ≤ (4 * K₁ + 12) * (|ε| / s) by positivity)
        linarith
      have m2 : 0 ≤ 2 * K₂ * (|ε| / s) * (|δ| / s) := by positivity
      linarith
    linarith

end StepCubes
end CoreLean

end
