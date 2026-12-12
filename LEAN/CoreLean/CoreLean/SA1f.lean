import CoreLean.SA1e

/-! # `lem:space-admissible`, SA1f: the units, the real part and the complex part on a cube of the walks

The steps "The units", "The real part" and "The complex part" of the proof (core l. 11136–11140). For a cube `□` of
`𝒟` of the walk sequence of the step `n` and `r ≤ R_W` with `□̃^{r+9} ⊂ Z`: `□` has a scale `j ≤ n`, the cube lifts to a
box of `ℤ⁴` of side `2(r + 10)L^{m_w + j} ≤ Ma_n/L`, the cells of `π_{n+1}` which meet it form a box `□'` of the
condition (i) of `def:pair-space` for `Z` with `s_{□'} ≤ 2Ma_{n+1}`, and the gauge of (i) on `□'` and the bounds (ii) of
`A'` give the representation `def:walk-cube`(iv) of `𝐔 = e^{ia₀A'}U` on `□̃^{r+9}` in the unit `a_j` with
`α = K₀/L + K₀/L²`, `K₀ = 2MB_rα₀`, and `α₁' = α₁/L + α₁/L²`; so `α + α₁' ≤ (4MB_rα₀ + 2α₁)/L < c'_Γ`.
* `box_sizes`, `qSmall_of_space`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Set

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The sizes of the box of `□̃^m`**, `m ≤ R_W + 9`, `j ≤ n`: `2(m + 1)L^{m_w + j} ≤ L^{m_M + n + 1}` (the cell width of
`π_{n+1}`) and `(m + 1)L^{m_w + j} + 1 ≤ L^{m_𝕋 + k}` (half the fine period). -/
lemma box_sizes {L mM mT k mw n j m RW : ℕ} (hL : 1 ≤ L) (hj : j ≤ n) (hnk : n < k) (hm : m ≤ RW + 9)
    (hsz : (20 + 2 * RW) * L * L ^ mw ≤ L ^ mM) (hT : 10 * L ^ mM < L ^ mT) :
    2 * (m + 1) * L ^ (mw + j) ≤ L ^ mM * L ^ (n + 1) ∧ (m + 1) * L ^ (mw + j) + 1 ≤ L ^ (mT + k) := by
  have hLj : L ^ j ≤ L ^ n := Nat.pow_le_pow_right hL hj
  have hLn : L ^ n * L = L ^ (n + 1) := (pow_succ L n).symm
  have hLk : L ^ n ≤ L ^ k := Nat.pow_le_pow_right hL hnk.le
  have h1 : 2 * (m + 1) * L ^ (mw + j) ≤ (20 + 2 * RW) * L ^ mw * L ^ n := by
    rw [pow_add L mw j]
    have : 2 * (m + 1) ≤ 20 + 2 * RW := by omega
    calc 2 * (m + 1) * (L ^ mw * L ^ j) = (2 * (m + 1)) * L ^ mw * L ^ j := by ring
      _ ≤ (20 + 2 * RW) * L ^ mw * L ^ n := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) hLj
  have h2 : (20 + 2 * RW) * L ^ mw * L ^ n * L ≤ L ^ mM * L ^ n := by
    calc (20 + 2 * RW) * L ^ mw * L ^ n * L = ((20 + 2 * RW) * L * L ^ mw) * L ^ n := by ring
      _ ≤ L ^ mM * L ^ n := Nat.mul_le_mul_right _ hsz
  have hL0 : 0 < L ^ n := Nat.pos_of_ne_zero (by positivity)
  refine ⟨?_, ?_⟩
  · calc 2 * (m + 1) * L ^ (mw + j) ≤ (20 + 2 * RW) * L ^ mw * L ^ n := h1
      _ ≤ (20 + 2 * RW) * L ^ mw * L ^ n * L := Nat.le_mul_of_pos_right _ hL
      _ ≤ L ^ mM * L ^ n := h2
      _ ≤ L ^ mM * L ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))
  · have h3 : (m + 1) * L ^ (mw + j) ≤ L ^ mM * L ^ n := by
      calc (m + 1) * L ^ (mw + j) ≤ 2 * (m + 1) * L ^ (mw + j) := by
            rw [mul_assoc 2]; exact Nat.le_mul_of_pos_left _ (by norm_num)
        _ ≤ (20 + 2 * RW) * L ^ mw * L ^ n := h1
        _ ≤ (20 + 2 * RW) * L ^ mw * L ^ n * L := Nat.le_mul_of_pos_right _ hL
        _ ≤ L ^ mM * L ^ n := h2
    have h4 : L ^ mM * L ^ n < L ^ mT * L ^ k := by
      calc L ^ mM * L ^ n < L ^ mT * L ^ n := Nat.mul_lt_mul_of_pos_right (by omega) hL0
        _ ≤ L ^ mT * L ^ k := Nat.mul_le_mul_left _ hLk
    rw [pow_add L mT k]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h3 h4)

open Classical in
/-- **The quadruple is small on `□̃^{r+9}`** with `α + α₁ < c` for `4MB_rα₀ + 2α₁ < Lc` (the units, the real part and
the complex part of the proof of `lem:space-admissible`). -/
theorem qSmall_of_space (G : GaugeGroup N) (hG : G.LieInput) {S : SeqDom} {n mw RW : ℕ}
    {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {Br α₀ α₁ c : ℝ} (hBr : 1 ≤ Br) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hc : 4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * α₁ < S.L * c)
    (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) (A' : XBonds S Z → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * PairConcrete.aC S) • A' b) * U b) (hA' : ∀ b, A' b ∈ G.lieC)
    (hsup : sp S.L S.k (n + 1) * sup1On S Z (formValue S Z A') ≤ α₁)
    (hgrad : sp S.L S.k (n + 1) ^ 2 * supGradOn S Z (supportedConfigValue S (fineSet S Z) U) (formValue S Z A') ≤ α₁)
    (hbox : ∀ B : CoverGridBox, PairBox S Z (n + 1) B →
      BoxGaugeG G S (supportedConfigValue S (fineSet S Z) U) (n + 1) B
        (boxSide S (n + 1) B / sp S.L S.k (n + 1) * Br * α₀))
    {qc : Cube (walkSeq S n mw hmw hC) hM hR} (hqc : (toDomainsDirichlet _ hM hR hD).InD qc) {r : ℕ} (hr : r ≤ RW)
    (hsub : ∀ x ∈ enl qc (r + 9), S.ef x ∈ Z)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (hΦ : Φ.U = pairConfig S q) :
    Φ ∈ QSmall G c (r + 9) qc := by
  have hj : (qc.1 : ℕ) ≤ n := scale_le_of_InD hD hqc
  obtain ⟨hs2, hT⟩ := box_sizes (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (m := r + 9) (RW := RW)
    S.Lpos hj hnk (by omega) hsz hT10
  have hle := cubeLo_le_hi hM hR qc (r + 9)
  have hs : ∀ ν, cubeHi hM hR qc (r + 9) ν - cubeLo hM hR qc (r + 9) ν < boxWidth S (n + 1) := by
    intro ν
    rw [cubeHi_sub_lo]
    have h : ((2 * (r + 9 + 1) * S.L ^ (mw + (qc.1 : ℕ)) : ℕ) : ℤ) ≤ ((S.L ^ S.mM * S.L ^ (n + 1) : ℕ) : ℤ) := by
      exact_mod_cast hs2
    have e : boxWidth S (n + 1) = S.L ^ S.mM * S.L ^ (n + 1) := rfl
    rw [e]
    push_cast at h ⊢
    show 2 * ((r + 9 : ℕ) + 1 : ℤ) * ((S.L : ℤ) ^ (mw + (qc.1 : ℕ))) - 1 < _
    push_cast
    linarith
  have hT' : (r + 9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (qc.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := hT
  set B := boxOf (boxWidth S (n + 1)) (boxWidth_odd S (n + 1)).pos _ _ hle with hBdef
  have hPB : PairBox S Z (n + 1) B :=
    pairBox_of_sites S (by omega) hZ hle hs (fun Y hY => hsub _ (projZ_mem_tcube hT' hY))
  obtain ⟨v, A, hv, hAl, hg, hb1, hb2⟩ := hbox B hPB
  -- the numbers
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hsp : sp S.L S.k (n + 1) = (S.L : ℝ) ^ n * S.L * eta S.L S.k := by simp only [sp]; ring
  have hLj : ((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ) ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL1 hj
  have hLj0 : (0 : ℝ) ≤ ((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ) := by positivity
  set K0 : ℝ := 2 * (S.L : ℝ) ^ S.mM * Br * α₀ with hK0
  have hK : boxSide S (n + 1) B / sp S.L S.k (n + 1) * Br * α₀ ≤ K0 := by
    have h1 := boxSide_boxOf_le S (n + 1) hle hs
    have hsp0 : 0 < sp S.L S.k (n + 1) := by rw [hsp]; positivity
    have h2 : boxSide S (n + 1) B / sp S.L S.k (n + 1) ≤ 2 * (S.L : ℝ) ^ S.mM := by
      rw [div_le_iff₀ hsp0]
      refine h1.trans (le_of_eq ?_)
      simp only [gridSide]; push_cast; ring
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Br * α₀ by positivity)
    rw [hK0]; linarith
  -- the lift and the gauge on `□̃^{r+9}`
  set Ur := supportedConfigValue S (fineSet S Z) U with hUr
  set Bf : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) :=
    fun μ x => PairConcrete.aC S • formValue S Z A' μ x with hBf
  have hsm := smallWith_of_lift G (walkSeq S n mw hmw hC) (qc.1 : ℕ) (Q := enl qc (r + 9))
    (P := B.fineSites (boxWidth S (n + 1)) 0) (liftZ (cubeCI hM hR qc))
    (fun x hx => boxOf_fineSites (boxWidth_odd S (n + 1)) hle (lift_mem_box hx)) (fun x _ => proj_liftZ _ x)
    (fun x μ hx _ => lift_bond_m hT' μ hx) Ur v A (a0 S) hv hAl hg (αa := K0 / S.L) (αb := K0 / (S.L : ℝ) ^ 2)
    ?hAa ?hAb Bf ?hBf (βa := α₁ / S.L) (βb := α₁ / (S.L : ℝ) ^ 2) ?hBa ?hBb (by positivity) (by positivity)
  case hAa =>
    intro μ z hz hz'
    have h := (hb1 μ z hz hz').trans hK
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heta.le, le_div_iff₀ hL0]
    have e : (S.L : ℝ) ^ n * (eta S.L S.k * ‖A μ z‖) * S.L = sp S.L S.k (n + 1) * ‖A μ z‖ := by rw [hsp]; ring
    calc ((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ) * (eta S.L S.k * ‖A μ z‖) * S.L ≤
          (S.L : ℝ) ^ n * (eta S.L S.k * ‖A μ z‖) * S.L := by gcongr
      _ ≤ K0 := by rw [e]; exact h
  case hAb =>
    intro μ ν z h1 h2 h3 h4
    have h := (hb2 μ ν z h1 h2 h3 h4).trans hK
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg heta.le, le_div_iff₀ (by positivity)]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg heta.le] at h
    have e : ((S.L : ℝ) ^ n) ^ 2 * (eta S.L S.k * ‖A ν (z + coverUnit μ) - A ν z‖) * (S.L : ℝ) ^ 2 =
        sp S.L S.k (n + 1) ^ 2 * ((eta S.L S.k)⁻¹ * ‖A ν (z + coverUnit μ) - A ν z‖) := by
      rw [hsp]; field_simp
    calc (((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ)) ^ 2 * (eta S.L S.k * ‖A ν (z + coverUnit μ) - A ν z‖) *
          (S.L : ℝ) ^ 2 ≤ ((S.L : ℝ) ^ n) ^ 2 * (eta S.L S.k * ‖A ν (z + coverUnit μ) - A ν z‖) * (S.L : ℝ) ^ 2 := by
          gcongr
      _ ≤ K0 := by rw [e]; exact h
  case hBf =>
    intro μ x
    refine (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 ?_))
    simp only [formValue]
    split_ifs with h
    · exact hA' _
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  case hBa =>
    intro μ x hx hx'
    have hb : x ∈ bondsOf (fineSet S Z) μ := ⟨hsub x hx, hsub _ hx'⟩
    have h1 : ‖formValue S Z A' μ x‖ ≤ sup1On S Z (formValue S Z A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S Z) q.1) (a := (μ, x)) hb
    rw [hBf, norm_smul, Complex.norm_real, Real.norm_of_nonneg heta.le, le_div_iff₀ hL0]
    have e : (S.L : ℝ) ^ n * (eta S.L S.k * sup1On S Z (formValue S Z A')) * S.L =
        sp S.L S.k (n + 1) * sup1On S Z (formValue S Z A') := by rw [hsp]; ring
    calc ((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ) * (eta S.L S.k * ‖formValue S Z A' μ x‖) * S.L ≤
          (S.L : ℝ) ^ n * (eta S.L S.k * sup1On S Z (formValue S Z A')) * S.L := by gcongr
      _ ≤ α₁ := by rw [e]; exact hsup
  case hBb =>
    intro μ ν x h1 h2 h3 h4
    have hp : PlaqIn (fineSet S Z) μ ν x := ⟨hsub x h1, hsub _ h2, hsub _ h3, hsub _ h4⟩
    have hg1 : ‖Transports.gradU (PairConcrete.aC S) Ur (formValue S Z A') (μ, ν) x‖ ≤
        supGradOn S Z Ur (formValue S Z A') :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S Z) q.1 q.2.1 q.2.2) (a := (μ, ν, x)) hp
    have e1 : Ad (Ur μ x) (Bf ν (x + unit _ μ)) - Bf ν x = PairConcrete.aC S • (PairConcrete.aC S •
        Transports.gradU (PairConcrete.aC S) Ur (formValue S Z A') (μ, ν) x) := by
      simp only [hBf, Transports.gradU, Dfw, Ad_smul, ← smul_sub, smul_smul]
      rw [mul_inv_cancel₀ (by simpa using heta.ne'), mul_one]
      rfl
    rw [e1, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg heta.le, le_div_iff₀ (by positivity)]
    have e : ((S.L : ℝ) ^ n) ^ 2 * (eta S.L S.k * (eta S.L S.k * supGradOn S Z Ur (formValue S Z A'))) *
        (S.L : ℝ) ^ 2 = sp S.L S.k (n + 1) ^ 2 * supGradOn S Z Ur (formValue S Z A') := by rw [hsp]; ring
    calc (((walkSeq S n mw hmw hC).L : ℝ) ^ (qc.1 : ℕ)) ^ 2 * (eta S.L S.k * (eta S.L S.k *
          ‖Transports.gradU (PairConcrete.aC S) Ur (formValue S Z A') (μ, ν) x‖)) * (S.L : ℝ) ^ 2 ≤
          ((S.L : ℝ) ^ n) ^ 2 * (eta S.L S.k * (eta S.L S.k * supGradOn S Z Ur (formValue S Z A'))) *
            (S.L : ℝ) ^ 2 := by gcongr
      _ ≤ α₁ := by rw [e]; exact hgrad
  -- the representation and the sum of the numbers
  refine ⟨K0 / S.L + K0 / (S.L : ℝ) ^ 2, α₁ / S.L + α₁ / (S.L : ℝ) ^ 2, by positivity, by positivity, ?_,
    Ur, Bf, ?_, hsm⟩
  · have hLL : (1 : ℝ) / (S.L : ℝ) ^ 2 ≤ 1 / S.L := by
      rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
    have hsum : K0 / S.L + K0 / (S.L : ℝ) ^ 2 + (α₁ / S.L + α₁ / (S.L : ℝ) ^ 2) ≤ (2 * K0 + 2 * α₁) / S.L := by
      have e1 : K0 / (S.L : ℝ) ^ 2 = K0 * (1 / (S.L : ℝ) ^ 2) := by ring
      have e2 : α₁ / (S.L : ℝ) ^ 2 = α₁ * (1 / (S.L : ℝ) ^ 2) := by ring
      have e3 : (2 * K0 + 2 * α₁) / S.L = 2 * K0 * (1 / S.L) + 2 * α₁ * (1 / S.L) := by ring
      have e4 : K0 / S.L = K0 * (1 / S.L) := by ring
      have e5 : α₁ / S.L = α₁ * (1 / S.L) := by ring
      rw [e1, e2, e3, e4, e5]
      have hK00 : 0 ≤ K0 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLL hK00, mul_le_mul_of_nonneg_left hLL hα₁.le]
    refine lt_of_le_of_lt hsum ?_
    rw [div_lt_iff₀ hL0]
    rw [hK0]; linarith
  · intro μ x hx hx'
    have hb : (μ, x) ∈ supportBondSet S (fineSet S Z) := ⟨hsub x hx, hsub _ hx'⟩
    rw [hΦ]
    show supportedConfigValue S (fineSet S Z) q.1 μ x = expU (Complex.I • Bf μ x) * Ur μ x
    simp only [supportedConfigValue, hUr, hBf, formValue, hrep, mul_smul]
    split_ifs with h0
    · rfl
    · exact absurd hb h0

end WalkFamilies
end CoreLean

end
