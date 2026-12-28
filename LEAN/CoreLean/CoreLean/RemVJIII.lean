module

public import CoreLean.RemVJY

@[expose] public section

/-! # `lem:remainder-local`(iii) for `𝐕_J(Y)`

At a quadruple admissible on `Y_s`, `|𝐕_J(Y; A)|` is at most the number of the terms with the union `Y` times the bounds
of `J_c` and `J_b` (`VJQ_Y` at the constant family), and for `x = ‖gA‖ ≤ 1` the quadratic part is at most its linear
part (`vj_arith`); with at most `128M⁴` terms (`card_terms_le`, `#(Y) ≤ 2⁴`), `|𝐕_J(Y; A)| ≤ C M⁴‖gA‖` (`VJQ_iii`).
* `vj_arith`, `VJQ_iii`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **The arithmetic of the bound of `𝐕_J(Y)`**: for `0 ≤ x ≤ 1` and at most `N₀` terms,
`n(3/2·d·2l·4u·k₁x + C_d(k₂x + 2l·u(k₂x)²)) ≤ N₀(3/2·d·2l·4u·k₁ + C_d(k₂ + 2l·u·k₂²))x`. -/
theorem vj_arith {cnt N0 d l u k₁ k₂ Cd x : ℝ} (hcnt0 : 0 ≤ cnt) (hcnt : cnt ≤ N0) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hu : 0 ≤ u) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hCd : 0 ≤ Cd) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    cnt * (3 / 2 * (d * (2 * l * (4 * u * (k₁ * x)))) + Cd * (k₂ * x + 2 * l * (u * (k₂ * x) ^ 2))) ≤
      N0 * (3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2)) * x := by
  have e : 3 / 2 * (d * (2 * l * (4 * u * (k₁ * x)))) + Cd * (k₂ * x + 2 * l * (u * (k₂ * x) ^ 2)) =
      (3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2 * x)) * x := by ring
  have hq : 0 ≤ 2 * l * u * k₂ ^ 2 := by positivity
  have h1 : Cd * (k₂ + 2 * l * u * k₂ ^ 2 * x) ≤ Cd * (k₂ + 2 * l * u * k₂ ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_right hq hx1)) hCd
  have hK : 0 ≤ 3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2) := by positivity
  rw [e]
  calc cnt * ((3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2 * x)) * x)
      ≤ cnt * ((3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2)) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1) hx) hcnt0
    _ ≤ N0 * ((3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2)) * x) :=
        mul_le_mul_of_nonneg_right hcnt (mul_nonneg hK hx)
    _ = N0 * (3 / 2 * d * 2 * l * 4 * u * k₁ + Cd * (k₂ + 2 * l * u * k₂ ^ 2)) * x := by ring

/-- **`lem:remainder-local`(iii) for `𝐕_J(Y)`**: `|𝐕_J(Y; A)| ≤ 128M⁴(3/2·d·2L³·4C_u K₁ + C_d(K₂ + 2L³C_uK₂²))‖gA‖`
for `‖gA‖ ≤ 1` and at most `128M⁴` terms with the union `Y`, `M = L^{m_M}`. -/
theorem VJQ_iii {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ rd Cd : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < rd ∧ 0 ≤ Cd ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ) (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
          Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ c ∈ cset, Yr (Sum.inl c) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n (cb (hS S) S.mT S.k n c).2) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys) →
      (∀ b ∈ bset, Yr (Sum.inr b) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n b.2) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys) →
      Admissible hD RW 𝔔 Ys (Quad.move U v) →
      ∀ (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      2 * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖) < a7 (hS S) rM →
      2 * detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
        ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖))) ≤ 1 →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖) ^ 2) < rd →
      ‖(g : ℂ) • A₀‖ ≤ 1 →
      (((cset.disjSum bset).filter (fun r => Yr r = Y)).card : ℝ) ≤ 128 * ((S.L : ℝ) ^ S.mM) ^ 4 →
      ‖VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y A₀‖ ≤
        128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * Cb₁) +
          Cd * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * Cb₂) ^ 2)) * ‖(g : ℂ) • A₀‖ := by
  obtain ⟨c, Cb₁, Cb₂, rd, Cd, hc, hCb₁, hCb₂, hrd, hCd, H⟩ := VJQ_Y G hG hGc hN h h28 rM hrM
  refine ⟨c, Cb₁, Cb₂, rd, Cd, hc, hCb₁, hCb₂, hrd, hCd, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v cset bset hcO hbO g Yr Y Ys hYc hYb
    hadm A₀ h1 h2 h3 h4 hx1 hcnt
  have hb := (H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 𝔔 h𝔔 U v (0 : ℂ →L[ℂ] _) cset bset hcO hbO g Yr Y Ys
    hYc hYb 0 (by simpa only [ContinuousLinearMap.zero_apply, add_zero] using hadm) A₀ h1 h2 h3 h4).2
  simp only [ContinuousLinearMap.zero_apply, add_zero] at hb
  have hL0 : 0 ≤ Lr (hS S) ^ 3 := pow_nonneg (Lr_pos (hS S)).le 3
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  exact hb.trans (vj_arith (Nat.cast_nonneg _) hcnt (detK_pos hG).le hL0 hCul (by positivity) (by positivity) hCd
    (norm_nonneg _) hx1)

end WalkFamilies
end CoreLean
