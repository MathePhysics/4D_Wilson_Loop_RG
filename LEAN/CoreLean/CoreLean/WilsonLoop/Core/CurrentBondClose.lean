module

public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The current of two fields which are close on single bonds

Core, `eq:current`, `lem:third-gauge-regular`.

* `norm_current_sub_le_of_bonds`: the currents at a bond of two unitary fields, which differ by at most `e` on the bonds of its six plaquettes, differ by at most `30N²e/|a|³`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CoreLean.SupportCont

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

/-- The imaginary parts of two unitary matrices differ at most by the matrices. -/
theorem norm_imW_sub_le_of_unitary {W W' : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : (W : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) (hW' : (W' : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) :
    ‖imW W - imW W'‖ ≤ ‖(W : Matrix (Fin N) (Fin N) ℂ) - W'‖ := by
  have hinv : ‖((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((W'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ = ‖(W : Matrix (Fin N) (Fin N) ℂ) - W'‖ := by
    have e : ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((W'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = -(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * ((W : Matrix (Fin N) (Fin N) ℂ) - W') * ((W'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, neg_sub]
    rw [e, norm_neg, opNorm_unitary_mul _ _ _ (unitary_inv hW) (unitary_inv hW')]
  have h2 : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have e : imW W - imW W' = (1 / (2 * Complex.I) : ℂ) • (((W : Matrix (Fin N) (Fin N) ℂ) - W') - (((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((W'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) := by
    unfold imW
    rw [← smul_sub]
    congr 1
    abel
  rw [e, norm_smul, h2]
  have h := norm_sub_le ((W : Matrix (Fin N) (Fin N) ℂ) - W') (((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((W'⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
  rw [hinv] at h
  linarith only [h]

/-- **The currents of two unitary fields which are close on the bonds of the six plaquettes of a bond** (Core, `eq:current`): the plaquettes of the second field are within one of the identity. -/
theorem norm_current_sub_le_of_bonds [NeZero N] (a : ℂ) (hG : G.LieInput) {U V : Config N n} (hU : U.IsGaugeField) (hV : V.IsGaugeField) {μ : Fin 4} {x : Site n} {e : ℝ}
    (he : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)), ∀ σ w, w ∈ plaqCorners y ν μ → w + unit n σ ∈ plaqCorners y ν μ → hs ((U σ w : Matrix (Fin N) (Fin N) ℂ) - (V σ w : Matrix (Fin N) (Fin N) ℂ)) ≤ e)
    (hp : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)), hs ((plaq V ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1) :
    ‖current a hG U μ x - current a hG V μ x‖ ≤ 30 * (N : ℝ) ^ 2 * e / ‖a‖ ^ 3 := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN₀ : (0 : ℝ) ≤ N := zero_le_one.trans hN₁
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN₀
  have hs₁ : Real.sqrt N ≤ N := by rw [Real.sqrt_le_left hN₀, sq]; exact le_mul_of_one_le_left hN₀ hN₁
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Fin 4, ν₀ ≠ μ := exists_ne μ
  have he₀ : 0 ≤ e := (hs_nonneg _).trans (he ν₀ hν₀ x (mem_insert_self _ _) ν₀ x (by simp [plaqCorners]) (by simp [plaqCorners]))
  have ha₀ : 0 ≤ (‖a‖ ^ 2)⁻¹ := by positivity
  -- the curvature
  have hcurv (ν : Fin 4) (hν : ν ≠ μ) (y : Site n) (hy : y ∈ ({x, x - unit n ν} : Finset (Site n))) : ‖curv a hG U ν μ y - curv a hG V ν μ y‖ ≤ (‖a‖ ^ 2)⁻¹ * (4 * N * e) := by
    have hpl : hs ((plaq U ν μ y : Matrix (Fin N) (Fin N) ℂ) - (plaq V ν μ y : Matrix (Fin N) (Fin N) ℂ)) ≤ 4 * e := by
      have h := hs_plaq_sub_le U V ν μ y (fun W hW ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl | rfl <;> exact hU _ _) (fun W hW ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl | rfl <;> exact hV _ _)
      have h₁ := he ν hν y hy ν y (by simp [plaqCorners]) (by simp [plaqCorners])
      have h₂ := he ν hν y hy μ (y + unit n ν) (by simp [plaqCorners]) (by simp [plaqCorners])
      have h₃ := he ν hν y hy ν (y + unit n μ) (by simp [plaqCorners]) (by rw [add_right_comm]; simp [plaqCorners])
      have h₄ := he ν hν y hy μ y (by simp [plaqCorners]) (by simp [plaqCorners])
      linarith only [h, h₁, h₂, h₃, h₄]
    have hpr (X X' : Matrix (Fin N) (Fin N) ℂ) : piProj hG X - piProj hG X' = piProj hG (X - X') := by simp [piProj, map_sub]
    unfold curv
    rw [← smul_sub, hpr, norm_smul, norm_inv, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ ha₀
    calc ‖piProj hG (imW (plaq U ν μ y) - imW (plaq V ν μ y))‖ ≤ Real.sqrt N * ‖imW (plaq U ν μ y) - imW (plaq V ν μ y)‖ := opNorm_proj_le hG _
      _ ≤ Real.sqrt N * ‖(plaq U ν μ y : Matrix (Fin N) (Fin N) ℂ) - (plaq V ν μ y : Matrix (Fin N) (Fin N) ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_imW_sub_le_of_unitary (plaq_mem_unitary hU ν μ y) (plaq_mem_unitary hV ν μ y)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt N * (Real.sqrt N * (4 * e)) := mul_le_mul_of_nonneg_left ((opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hpl (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
      _ = 4 * N * e := by rw [← mul_assoc, hsN]; ring
  have hcV (ν : Fin 4) (hν : ν ≠ μ) (y : Site n) (hy : y ∈ ({x, x - unit n ν} : Finset (Site n))) : ‖curv a hG V ν μ y‖ ≤ (‖a‖ ^ 2)⁻¹ * N :=
    (opNorm_curv_le a hG V ν μ y (plaq_mem_unitary hV ν μ y)).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN₀ (hp ν hν y hy)) ha₀)
  -- one of the three terms
  have hterm (ν : Fin 4) : ‖(if ν ≠ μ then Dbw a U ν (curv a hG U ν μ) x else 0) - (if ν ≠ μ then Dbw a V ν (curv a hG V ν μ) x else 0)‖ ≤ if ν ≠ μ then ‖a‖⁻¹ * ((‖a‖ ^ 2)⁻¹ * (10 * (N : ℝ) ^ 2 * e)) else 0 := by
    split_ifs with hν
    · have hx : x ∈ ({x, x - unit n ν} : Finset (Site n)) := mem_insert_self _ _
      have hy : x - unit n ν ∈ ({x, x - unit n ν} : Finset (Site n)) := mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨u, hu⟩ : ∃ u, u = U ν (x - unit n ν) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = V ν (x - unit n ν) := ⟨_, rfl⟩
      have hu₁ : (u : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := by rw [hu]; exact hU _ _
      have hv₁ : (v : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := by rw [hv]; exact hV _ _
      have huv : ‖(u : Matrix (Fin N) (Fin N) ℂ) - v‖ ≤ N * e := by
        rw [hu, hv]
        exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul hs₁ (he ν hν _ hy ν (x - unit n ν) (by simp [plaqCorners]) (by simp [plaqCorners])) (hs_nonneg _) hN₀)
      obtain ⟨A, hA⟩ : ∃ A, A = curv a hG U ν μ (x - unit n ν) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = curv a hG V ν μ (x - unit n ν) := ⟨_, rfl⟩
      have hAB : ‖A - B‖ ≤ (‖a‖ ^ 2)⁻¹ * (4 * N * e) := by rw [hA, hB]; exact hcurv ν hν _ hy
      have hB₁ : ‖B‖ ≤ (‖a‖ ^ 2)⁻¹ * N := by rw [hB]; exact hcV ν hν _ hy
      have hinv : ‖((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ N * e := by
        have e' : ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = -(((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * ((u : Matrix (Fin N) (Fin N) ℂ) - v) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, neg_sub]
        rw [e', norm_neg, opNorm_unitary_mul _ _ _ (unitary_inv hu₁) (unitary_inv hv₁)]
        exact huv
      have hAd : ‖Ad u⁻¹ A - Ad v⁻¹ B‖ ≤ (‖a‖ ^ 2)⁻¹ * (4 * N * e) + 2 * ((‖a‖ ^ 2)⁻¹ * N * (N * e)) := by
        have hn₁ : ‖((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * B‖ = ‖B‖ := by
          have h := opNorm_unitary_mul ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) 1 B (unitary_inv hu₁) (Submonoid.one_mem _)
          rwa [Matrix.mul_one] at h
        have hn₂ (X : Matrix (Fin N) (Fin N) ℂ) : ‖X * (v : Matrix (Fin N) (Fin N) ℂ)‖ = ‖X‖ := by
          have h := opNorm_unitary_mul 1 (v : Matrix (Fin N) (Fin N) ℂ) X (Submonoid.one_mem _) hv₁
          rwa [Matrix.one_mul] at h
        have e' : Ad u⁻¹ A - Ad v⁻¹ B = Ad u⁻¹ (A - B) + (((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * B * ((u : Matrix (Fin N) (Fin N) ℂ) - v) + (((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) * (B * (v : Matrix (Fin N) (Fin N) ℂ))) := by
          simp only [Ad, inv_inv]
          noncomm_ring
        rw [e']
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
        · rw [opNorm_Ad_unitary (unitary_inv hu₁)]
          exact hAB
        · have k₁ : ‖((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) * B * ((u : Matrix (Fin N) (Fin N) ℂ) - v)‖ ≤ (‖a‖ ^ 2)⁻¹ * N * (N * e) :=
            (norm_mul_le _ _).trans (mul_le_mul (hn₁.trans_le hB₁) huv (norm_nonneg _) (mul_nonneg ha₀ hN₀))
          have k₂ : ‖(((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) * (B * (v : Matrix (Fin N) (Fin N) ℂ))‖ ≤ N * e * ((‖a‖ ^ 2)⁻¹ * N) :=
            (norm_mul_le _ _).trans (mul_le_mul hinv ((hn₂ B).trans_le hB₁) (norm_nonneg _) (mul_nonneg hN₀ he₀))
          linarith only [k₁, k₂]
      have hval (W : Config N n) : W.val ⟨x, ν, false⟩ = (W ν (x - unit n ν))⁻¹ := by simp [Config.val]
      unfold Dbw
      rw [← smul_sub, norm_smul, norm_inv, hval, hval, ← hu, ← hv, ← hA, ← hB]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e' : (Ad u⁻¹ A - curv a hG U ν μ x) - (Ad v⁻¹ B - curv a hG V ν μ x) = (Ad u⁻¹ A - Ad v⁻¹ B) - (curv a hG U ν μ x - curv a hG V ν μ x) := by abel
      rw [e']
      refine (norm_sub_le _ _).trans ((add_le_add hAd (hcurv ν hν x hx)).trans ?_)
      have hNN : (N : ℝ) * e ≤ (N : ℝ) ^ 2 * e := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN₀ hN₁) he₀
      have h := mul_le_mul_of_nonneg_left hNN ha₀
      have e₁ : (‖a‖ ^ 2)⁻¹ * (4 * N * e) + 2 * ((‖a‖ ^ 2)⁻¹ * N * (N * e)) + (‖a‖ ^ 2)⁻¹ * (4 * N * e) = 8 * ((‖a‖ ^ 2)⁻¹ * (N * e)) + 2 * ((‖a‖ ^ 2)⁻¹ * ((N : ℝ) ^ 2 * e)) := by ring
      have e₂ : (‖a‖ ^ 2)⁻¹ * (10 * (N : ℝ) ^ 2 * e) = 10 * ((‖a‖ ^ 2)⁻¹ * ((N : ℝ) ^ 2 * e)) := by ring
      rw [e₁, e₂]
      linarith only [h]
    · simp
  unfold current Ds2
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun ν _ ↦ hterm ν).trans_eq ?_)
  rw [← sum_filter, filter_ne', sum_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv, pow_succ ‖a‖ 2, mul_inv]
  norm_num
  ring

end CoreLean.WilsonLoop

end
