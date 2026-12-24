module

public import CoreLean.LACubeScale5

@[expose] public section

/-! # A cube constituent at one scale: the bound in the variables of the cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind", the bounds of the four parts
at one scale `j` (see `LACubeScale5`). `KCube_scale_core`: `KCube_scale_bound` read through `parts_simplify` at
`x = L^{m−j}`, `h_j = a_j/a_m = 1/x`, `Ma_m = Mxa_j`, `Ma_{m−1} = Mxa_j/L` and `#Zs ≤ #Z ≤ 10⁴M⁴x⁴` (`card_cube4Points`):
the sum over the terms at the scale `j` is at most
`CK^6M^{p_ns}E₀ηh_j^{β_d} + W(E₀ + |β_j|P)ηh_j + [m ≤ j + N_t](C/𝗆)(E₀ + |β_j|P)η·c_T·10⁴M⁴L^{4N_t}`,
with `K = 1 + C₂₀/𝗆`, `P = 1600(c₁₅𝗆)²` and `W = scaleW`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

open Classical in
/-- **The cube constituent at one scale, in the variables of the cube** (see the module documentation). -/
theorem KCube_scale_core (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ a C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      (c_u : ZoneChart D.S D.Q univ j (hjm.trans (Nat.le_of_succ_le D.hm))),
      C ≤ (D.S.L : ℝ) ^ D.S.mM → 1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ellT D.S.L D.S.mT →
      3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2 →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
    ∀ (T : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
    ∀ (βj ℓr : ℝ), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs D.S D.Q (hjm.trans (Nat.le_of_succ_le D.hm)) c_u T βj ℓr →
      32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ℓr → βw j = (N : ℝ) * βj →
      C * (D.η + D.γ₀) ≤ 1 → C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      ‖∑ τ ∈ (oldTerms_finite (by omega : n ≤ D.S.k) OD).toFinset.filter
          (fun τ => InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ ∧ τ.scale = j),
        termWeight βw τ * cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H τ‖ ≤
      C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
          (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β +
        scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (D.S.L : ℝ) ((D.S.L : ℝ) ^ D.S.mM) *
          (E₀ + |βw j| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * D.η * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) +
        (if D.m ≤ j + OD.Nt then C / min α₀ α₁ * (E₀ + |βw j| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * D.η *
          (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) ^ OD.Nt) ^ 4)) else 0) := by
  obtain ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, hKS⟩ :=
    KCube_scale_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ
  refine ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, fun D hβ hcD n hn hR hΩ hL OD hDm hgood hDζ E βw
    cZ j hj1 hjm c₀' c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM' T hET βj ℓr hRef hℓr hβw
    hC1 hC2 => ?_⟩
  have hb := hKS D hβ hcD hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm c₀' c_u hCM_M hδM hℓ hsmall hα₀ hα₁ hα₀a hα₁a
    hE₀ hκ hCM' T hET βj ℓr hRef hℓr hβw hC1 hC2
  refine hb.trans ?_
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  have hL1 : (1 : ℝ) ≤ D.S.L := by exact_mod_cast D.S.Lpos
  have hL0 : (0 : ℝ) < D.S.L := by linarith
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hspm := Lattices.sp_pos (k := D.S.k) D.S.Lpos D.m
  -- `x = L^{m−j}`
  have hx : (1 : ℝ) ≤ (D.S.L : ℝ) ^ (D.m - j) := one_le_pow₀ hL1
  have hx0 : (0 : ℝ) < (D.S.L : ℝ) ^ (D.m - j) := by linarith
  have hs₀ : stepSide D.S D.m = (D.S.L : ℝ) ^ D.S.mM * (D.S.L : ℝ) ^ (D.m - j) * sp D.S.L D.S.k j := by
    rw [stepSide_eq_pow_sp D.S hjm]; push_cast; rw [pow_add]
  have hs₁ : stepSide D.S (D.m - 1) =
      (D.S.L : ℝ) ^ D.S.mM * (D.S.L : ℝ) ^ (D.m - j) * sp D.S.L D.S.k j / (D.S.L : ℝ) := by
    have e := stepSide_add (S := D.S) (D.m - 1) 1
    rw [show D.m - 1 + 1 = D.m by have := D.hm1; omega, pow_one, hs₀] at e
    rw [e]; field_simp
  have hhq : sp D.S.L D.S.k j / sp D.S.L D.S.k D.m = 1 / (D.S.L : ℝ) ^ (D.m - j) := by
    rw [WalkFamilies.sp_eq_a0 j, WalkFamilies.sp_eq_a0 D.m]
    have ha0 := a0_pos D.S
    have e : (D.S.L : ℝ) ^ D.m = (D.S.L : ℝ) ^ j * (D.S.L : ℝ) ^ (D.m - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjm]
    push_cast
    rw [e]
    have : (0 : ℝ) < (D.S.L : ℝ) ^ j := by positivity
    field_simp
  have hZ : ((cube4Points D.S j D.m D.k).card : ℝ) ≤
      10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) ^ (D.m - j)) ^ 4 := by
    have h := card_cube4Points D.S hjm (by have := D.S.mM_le; omega) hmk D.k
    have h' : ((cube4Points D.S j D.m D.k).card : ℝ) ≤ ((10 ^ 4 * (D.S.L ^ (D.S.mM + (D.m - j))) ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast h
    refine h'.trans (le_of_eq ?_)
    push_cast; rw [pow_add]; ring
  have key := parts_simplify (cube4Points D.S j D.m D.k) (cube4Sites D.S j D.m D.k) (κ := κ) (C := C) (C₂₀ := C₂₀)
    (c₁₅ := c₁₅) (mm := min α₀ α₁) (E₀ := E₀) (η := D.η) (B := |βw j|) (δ := P₀.δ) (Lr := (D.S.L : ℝ))
    (M := (D.S.L : ℝ) ^ D.S.mM) (x := (D.S.L : ℝ) ^ (D.m - j)) (a := sp D.S.L D.S.k j)
    (s₁ := stepSide D.S (D.m - 1)) (s₀ := stepSide D.S D.m) (hq := sp D.S.L D.S.k j / sp D.S.L D.S.k D.m)
    (aN := C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
      (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β) (Lt := (D.S.L : ℝ) ^ OD.Nt) (q := D.m - 1 - j)
    (D.m ≤ j + OD.Nt) hC.le hC₂₀.le hc₁₅.le (lt_min hα₀ hα₁) hE₀.le D.hη.le (abs_nonneg _) P₀.δ_pos hL1
    (one_le_pow₀ hL1) hx hspj hκ hs₁ hs₀ hhq hZ (card_cube4Sites D.S hjk D.k)
    (fun hc => pow_le_pow_right₀ hL1 (by omega))
    (fun hc => by
      rw [eq_div_iff hL0.ne', ← pow_succ]
      congr 1
      omega)
  refine key.trans (le_of_eq ?_)
  rw [hhq]
  ring

end RetainedSmallField
end CoreLean
