module

public import CoreLean.NearDerivCauchy
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-! # `prop:near-derivatives`(ii): the derivatives of the composition

Proof of `prop:near-derivatives`(ii), for an abstract field `𝓗` of the data and an abstract function `F` of the field
(the instances are the field of the chart and the term at the pair of `e^{ia₀𝐀}`, `NearDerivField`).

"We first bound the derivatives of `𝓗` at `B''`. […] by the symmetry of the derivative we may assume that the maximum is
attained at `l = 1`. […] The derivative `D^s𝓗(B'')[B'₁, …, B'_s]` is the mixed derivative […] of `K(t)` […], and Cauchy's
estimate […] gives `eq:near-field-derivatives`." (`field_iter_bound`: the direction of the largest distance is moved to the
last place by the symmetry of the iterated derivative; the derivative of the order `s` is then the derivative of the order
`s − 1` of `y ↦ D𝓗(y)[u]`, which is bounded on the polydisc by `eq:near-field-derivative`, and Cauchy's estimate
`cauchy_iter_prod` on the radius `r_H/(2s)` bounds it.)

"By the formula for the derivatives of a composition, `D^m𝐄̃_X(B'')[B₁, …, B_m]` is the sum over the partitions of the
derivatives of the order `r` of `F` at `𝓗(B'')` applied to `h₁, …, h_r`. […] Cauchy's estimate bounds it by
`S∏_p(2r‖h_p‖_X/α₂)`." (`term_iter_bound`, `comp_iter_bound`: Faà di Bruno `iteratedFDeriv_comp` over the ordered
partitions, and Cauchy's estimate for `F` on the radius `α₂/(4(r + 1))` of `‖·‖_X` around `𝓗(B'')`; the part which
contains the direction `i₀` carries its weight, the others the bound `w ⩽ 1`.)
* `IsSupOf.add_smul_le`, `IsSupOf.zero_le`, `field_iter_bound`, `term_iter_bound`, `compConst`, `comp_iter_bound`. -/

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {D K G' : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] [NormedAddCommGroup K]
  [NormedSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup G'] [NormedSpace ℂ G']

omit [CompleteSpace K] in
theorem IsSupOf.add_smul_le {ι : Type*} {L : ι → K →L[ℂ] G'} {q : K → ℝ} (hq : IsSupOf L q)
    (hq0 : ∀ x, 0 ≤ q x) (y v : K) (t : ℂ) : q (y + t • v) ≤ q y + ‖t‖ * q v :=
  hq.2 _ _ (add_nonneg (hq0 y) (mul_nonneg (norm_nonneg t) (hq0 v))) fun k => by
    rw [map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add (hq.1 y k) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hq.1 v k) (norm_nonneg t)

omit [CompleteSpace K] in
theorem IsSupOf.zero_le {ι : Type*} {L : ι → K →L[ℂ] G'} {q : K → ℝ} (hq : IsSupOf L q) : q 0 ≤ 0 :=
  hq.2 _ _ le_rfl fun k => by rw [map_zero, norm_zero]

omit [CompleteSpace D] in
/-- **`eq:near-field-derivatives`**: `‖Dⁿ𝓗(B)[v]‖_X ⩽ C_H w(v_{i₀})(2n/r_H)^{n−1}∏ᵢ‖vᵢ‖` for `‖B‖ ⩽ r_H/4`. -/
theorem field_iter_bound (H : D → K) {ι : Type*} (L : ι → K →L[ℂ] G') {pX : K → ℝ} (hq : IsSupOf L pX)
    (hpX0 : ∀ A, 0 ≤ pX A) {rH CH : ℝ} (hrH : 0 < rH) (w : D → ℝ)
    (hH : ∀ B, ‖B‖ < rH → AnalyticAt ℂ H B)
    (hDH : ∀ B, ‖B‖ < rH → ∀ u, pX (fderiv ℂ H B u) ≤ CH * w u * ‖u‖)
    (n : ℕ) (hn : 0 < n) (B : D) (hB : ‖B‖ ≤ rH / 4) (v : Fin n → D) (i₀ : Fin n) :
    pX (iteratedFDeriv ℂ n H B v) ≤ CH * w (v i₀) * (2 * n / rH) ^ (n - 1) * ∏ i, ‖v i‖ := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have hBr : ‖B‖ < rH := by linarith only [hB, hrH]
  -- the direction `i₀` in the last place
  set σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap i₀ (Fin.last s) with hσ
  set v' : Fin (s + 1) → D := v ∘ σ with hv'
  have hperm : iteratedFDeriv ℂ (s + 1) H B v = iteratedFDeriv ℂ (s + 1) H B v' :=
    (ContDiffAt.iteratedFDeriv_comp_perm ((hH B hBr).contDiffAt (n := ω)) v σ).symm
  have hlast : v' (Fin.last s) = v i₀ := by
    rw [hv', Function.comp_apply, hσ, Equiv.swap_apply_right]
  -- the derivative of the order `s` of `y ↦ D𝓗(y)[u]`
  set u := v i₀ with hu
  have hright := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := H) (x := B) v'
  have hleft : iteratedFDeriv ℂ s (fun y => fderiv ℂ H y u) B (Fin.init v') =
      iteratedFDeriv ℂ s (fun y => fderiv ℂ H y) B (Fin.init v') u := by
    have e : (fun y => fderiv ℂ H y u) = (ContinuousLinearMap.apply ℂ K u) ∘ fderiv ℂ H := rfl
    rw [e, (ContinuousLinearMap.apply ℂ K u).iteratedFDeriv_comp_left ((hH B hBr).fderiv.contDiffAt)
      (le_refl (s : WithTop ℕ∞))]
    rfl
  rw [hlast] at hright
  rw [hperm, hright, ← hleft]
  -- Cauchy's estimate
  have hf : ∀ y : D, ‖y‖ < rH → AnalyticAt ℂ (fun y => fderiv ℂ H y u) y := fun y hy =>
    AnalyticAt.comp (f := fderiv ℂ H) (x := y) ((ContinuousLinearMap.apply ℂ K u).analyticAt (fderiv ℂ H y))
      (hH y hy).fderiv
  have hp : ∀ (y v : D) (t : ℂ), ‖y + t • v‖ ≤ ‖y‖ + ‖t‖ * ‖v‖ := fun y v t => by
    rw [← norm_smul]; exact norm_add_le _ _
  have hρ : 0 < rH / (2 * ((s : ℝ) + 1)) := by positivity
  have hy : ‖B‖ + s * (rH / (2 * ((s : ℝ) + 1))) < rH := by
    have h1 : (s : ℝ) * (rH / (2 * ((s : ℝ) + 1))) ≤ rH / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hrH, (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    linarith only [hB, h1, hrH]
  have hk := cauchy_iter_prod L (fun y => fderiv ℂ H y u) (fun y => ‖y‖) hp (by rw [norm_zero])
    (fun _ => norm_nonneg _) hq hρ hf (fun y hy => hDH y hy u) s B hy (Fin.init v')
  have hM : 0 ≤ CH * w u * ‖u‖ / (rH / (2 * ((s : ℝ) + 1))) ^ s * ∏ i, ‖Fin.init v' i‖ := by
    have := hpX0 (fderiv ℂ H B u)
    have h2 := hDH B hBr u
    have : 0 ≤ CH * w u * ‖u‖ := le_trans this h2
    positivity
  refine (hq.2 _ _ hM hk).trans (le_of_eq ?_)
  -- the constants
  have hprod : ∏ i, ‖v i‖ = (∏ i, ‖Fin.init v' i‖) * ‖u‖ := by
    rw [← hlast]
    have h1 : ∏ i, ‖v' i‖ = (∏ i : Fin s, ‖v' i.castSucc‖) * ‖v' (Fin.last s)‖ := Fin.prod_univ_castSucc _
    have h2 : ∏ i, ‖v' i‖ = ∏ i, ‖v i‖ := Equiv.prod_comp σ (fun i => ‖v i‖)
    rw [← h2, h1]
    rfl
  rw [hprod]
  push_cast
  rw [div_pow, div_div_eq_mul_div, div_pow]
  ring

omit [CompleteSpace D] [CompleteSpace K] in
/-- **Cauchy's estimate for `F`**: `|D^rF(A)[h]| ⩽ S(4(r + 1)/α₂)^r∏_p‖h_p‖_X` for `‖A‖_X ⩽ α₂/2`. -/
theorem term_iter_bound (F : K → ℂ) {ι : Type*} (L : ι → K →L[ℂ] G') {pX : K → ℝ} (hq : IsSupOf L pX)
    (hpX0 : ∀ A, 0 ≤ pX A) {α₂ S : ℝ} (hα₂ : 0 < α₂) (hF : ∀ A, pX A < α₂ → AnalyticAt ℂ F A ∧ ‖F A‖ ≤ S)
    (r : ℕ) (A : K) (hA : pX A ≤ α₂ / 2) (h : Fin r → K) :
    ‖iteratedFDeriv ℂ r F A h‖ ≤ S * (4 * (r + 1) / α₂) ^ r * ∏ p, pX (h p) := by
  have hq1 : IsSupOf (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ) (fun z : ℂ => ‖z‖) :=
    ⟨fun x _ => le_rfl, fun x γ _ h => h ()⟩
  have hρ : 0 < α₂ / (4 * ((r : ℝ) + 1)) := by positivity
  have hy : pX A + r * (α₂ / (4 * ((r : ℝ) + 1))) < α₂ := by
    have h1 : (r : ℝ) * (α₂ / (4 * ((r : ℝ) + 1))) ≤ α₂ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hα₂, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith only [hA, h1, hα₂]
  have hk := cauchy_iter_prod (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ) F pX (hq.add_smul_le hpX0) hq.zero_le
    hpX0 hq1 hρ (fun A hA => (hF A hA).1) (fun A hA => (hF A hA).2) r A hy h ()
  rw [ContinuousLinearMap.id_apply] at hk
  refine hk.trans (le_of_eq ?_)
  rw [div_pow, div_pow, div_div_eq_mul_div]
  ring

/-- The constant of `comp_iter_bound`. -/
def compConst (m : ℕ) (CH rH : ℝ) : ℝ :=
  4 * (m + 1) * max 1 CH * max 1 (2 * (m + 1) / rH) ^ m

omit [CompleteSpace D] in
/-- **`eq:near-derivatives`, abstract**: `|D^m(F ∘ 𝓗)(B)[v]| ⩽ #𝒫_m·S(C_m/α₂)^m w(v_{i₀})∏ᵢ‖vᵢ‖`. -/
theorem comp_iter_bound (H : D → K) (F : K → ℂ) {ι : Type*} (L : ι → K →L[ℂ] G') {pX : K → ℝ}
    (hq : IsSupOf L pX) (hpX0 : ∀ A, 0 ≤ pX A) {rH CH α₂ S : ℝ} (hrH : 0 < rH) (hCH : 0 ≤ CH) (hα₂ : 0 < α₂)
    (hα₂1 : α₂ ≤ 1) (w : D → ℝ) (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∀ u, w u ≤ 1)
    (hH : ∀ B, ‖B‖ < rH → AnalyticAt ℂ H B)
    (hDH : ∀ B, ‖B‖ < rH → ∀ u, pX (fderiv ℂ H B u) ≤ CH * w u * ‖u‖)
    (hF : ∀ A, pX A < α₂ → AnalyticAt ℂ F A ∧ ‖F A‖ ≤ S)
    (m : ℕ) (B : D) (hB : ‖B‖ ≤ rH / 4) (hHB : pX (H B) ≤ α₂ / 2) (v : Fin m → D) (i₀ : Fin m) :
    ‖iteratedFDeriv ℂ m (F ∘ H) B v‖ ≤
      Fintype.card (OrderedFinpartition m) * (S * (compConst m CH rH / α₂) ^ m * w (v i₀) * ∏ i, ‖v i‖) := by
  have hBr : ‖B‖ < rH := by linarith only [hB, hrH]
  have hS : 0 ≤ S := (norm_nonneg _).trans (hF _ (by linarith only [hHB, hα₂])).2
  have hm : 0 < m := Fin.pos i₀
  -- Faà di Bruno
  rw [iteratedFDeriv_comp (hF _ (by linarith only [hHB, hα₂])).1.contDiffAt (hH B hBr).contDiffAt
    (le_refl (m : WithTop ℕ∞))]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, OrderedFinpartition.applyOrderedFinpartition_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  -- the bound of one partition
  set Λ := max 1 (2 * ((m : ℝ) + 1) / rH) with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hcm : c.length ≤ m := c.length_le
  have hpart : ∀ p : Fin c.length, pX (ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p)) ≤
      CH * Λ ^ m * (if p = c.index i₀ then w (v i₀) else 1) * ∏ j, ‖v (c.emb p j)‖ := fun p => by
    have hs := c.partSize_pos p
    have hsm : c.partSize p ≤ m := c.partSize_le p
    have hΛs : (2 * (c.partSize p : ℝ) / rH) ^ (c.partSize p - 1) ≤ Λ ^ m := by
      have h1 : 2 * (c.partSize p : ℝ) / rH ≤ Λ := by
        refine le_trans ?_ (le_max_right _ _)
        have : (c.partSize p : ℝ) ≤ m + 1 := by
          have := (Nat.cast_le (α := ℝ)).2 hsm; linarith only [this]
        exact div_le_div_of_nonneg_right (by linarith only [this]) hrH.le
      calc (2 * (c.partSize p : ℝ) / rH) ^ (c.partSize p - 1) ≤ Λ ^ (c.partSize p - 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ Λ ^ m := pow_le_pow_right₀ hΛ1 (by omega)
    have hb := field_iter_bound H L hq hpX0 hrH w hH hDH (c.partSize p) hs B hB (v ∘ c.emb p)
    have hP : 0 ≤ ∏ j, ‖(v ∘ c.emb p) j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have key : ∀ j₀, pX (ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p)) ≤
        CH * w ((v ∘ c.emb p) j₀) * Λ ^ m * ∏ j, ‖(v ∘ c.emb p) j‖ := fun j₀ => by
      have hwj0 := hw0 ((v ∘ c.emb p) j₀)
      calc pX (ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p)) ≤ _ := hb j₀
        _ ≤ CH * w ((v ∘ c.emb p) j₀) * Λ ^ m * ∏ j, ‖(v ∘ c.emb p) j‖ := by gcongr
    split_ifs with hp
    · subst hp
      have h := key (c.invEmbedding i₀)
      rw [Function.comp_apply, c.emb_invEmbedding] at h
      refine h.trans (le_of_eq ?_)
      simp only [Function.comp_apply]
      ring
    · have hwj := hw1 ((v ∘ c.emb p) ⟨0, hs⟩)
      calc pX (ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p)) ≤ _ := key ⟨0, hs⟩
        _ ≤ CH * 1 * Λ ^ m * ∏ j, ‖(v ∘ c.emb p) j‖ := by gcongr
        _ = CH * Λ ^ m * 1 * ∏ j, ‖v (c.emb p j)‖ := by ring_nf; rfl
  -- the product over the parts
  have hT := term_iter_bound F L hq hpX0 hα₂ hF c.length (H B) hHB
    (fun p => ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p))
  have hprodle : ∏ p, pX (ftaylorSeries ℂ H B (c.partSize p) (v ∘ c.emb p)) ≤
      ∏ p : Fin c.length, (CH * Λ ^ m * (if p = c.index i₀ then w (v i₀) else 1) * ∏ j, ‖v (c.emb p j)‖) :=
    Finset.prod_le_prod₀ (fun p _ => hpX0 _) fun p _ => hpart p
  have hprodeq : ∏ p : Fin c.length, (CH * Λ ^ m * (if p = c.index i₀ then w (v i₀) else 1) *
      ∏ j, ‖v (c.emb p j)‖) = (CH * Λ ^ m) ^ c.length * w (v i₀) * ∏ i, ‖v i‖ := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_ite_eq', c.prod_sigma_eq_prod (fun i => ‖v i‖)]
  rw [hprodeq] at hprodle
  -- the constants
  have hbase : 4 * ((c.length : ℝ) + 1) / α₂ * (CH * Λ ^ m) ≤ compConst m CH rH / α₂ := by
    unfold compConst
    rw [← hΛ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hα₂]
    have hr1 : (c.length : ℝ) + 1 ≤ m + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 hcm; linarith only [this]
    have hΛm : 0 ≤ Λ ^ m := by positivity
    calc 4 * ((c.length : ℝ) + 1) * (CH * Λ ^ m) = 4 * ((c.length : ℝ) + 1) * CH * Λ ^ m := by ring
      _ ≤ 4 * ((m : ℝ) + 1) * max 1 CH * Λ ^ m := by
        gcongr
        · exact le_max_right _ _
  have hC1 : 1 ≤ compConst m CH rH / α₂ := by
    rw [le_div_iff₀ hα₂, one_mul]
    unfold compConst
    rw [← hΛ]
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) + 1) := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith only [this]
    have h2 : (1 : ℝ) ≤ Λ ^ m := one_le_pow₀ hΛ1
    have h3 : (1 : ℝ) ≤ max 1 CH := le_max_left _ _
    have : (1 : ℝ) ≤ 4 * ((m : ℝ) + 1) * max 1 CH * Λ ^ m :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h3) h2
    linarith only [this, hα₂1]
  have hX : (4 * ((c.length : ℝ) + 1) / α₂) ^ c.length * (CH * Λ ^ m) ^ c.length ≤
      (compConst m CH rH / α₂) ^ m := by
    rw [← mul_pow]
    calc (4 * ((c.length : ℝ) + 1) / α₂ * (CH * Λ ^ m)) ^ c.length ≤ (compConst m CH rH / α₂) ^ c.length :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (compConst m CH rH / α₂) ^ m := pow_le_pow_right₀ hC1 hcm
  have hwP : 0 ≤ w (v i₀) * ∏ i, ‖v i‖ := mul_nonneg (hw0 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc _ ≤ S * (4 * ((c.length : ℝ) + 1) / α₂) ^ c.length * ∏ p, pX (ftaylorSeries ℂ H B (c.partSize p)
        (v ∘ c.emb p)) := hT
    _ ≤ S * (4 * ((c.length : ℝ) + 1) / α₂) ^ c.length * ((CH * Λ ^ m) ^ c.length * w (v i₀) * ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_left hprodle (by positivity)
    _ = S * ((4 * ((c.length : ℝ) + 1) / α₂) ^ c.length * (CH * Λ ^ m) ^ c.length) *
        (w (v i₀) * ∏ i, ‖v i‖) := by ring
    _ ≤ S * (compConst m CH rH / α₂) ^ m * (w (v i₀) * ∏ i, ‖v i‖) := by gcongr
    _ = S * (compConst m CH rH / α₂) ^ m * w (v i₀) * ∏ i, ‖v i‖ := by ring

end RetainedSmallField
end CoreLean

end
