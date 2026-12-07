import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# A critical configuration for regular data — the induction in the proof of `thm:minimiser`

The proof of `thm:minimiser`(i) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
the paragraphs "The data of the truncated sequences", "The induction" and "The bound at the last
step") constructs, for data `V` regular with a constant `ε₁ ≤ a^v_1`, a critical configuration
`U ∈ 𝔘(B_lc ε₁) ∩ 𝔙(V)`, by induction over the truncated sequences `S_0, …, S_k`: the data of
`S_{m-1}` come from those of `S_m` by `lem:data-extension`; the critical configuration of `S_m` is
the move of that of `S_{m-1}` given by `lem:nearby-critical` (`thm:critical`(i) at the pair
`(U_{m-1}, J(U_{m-1}))`, through `lem:plaquette-fields`(ii)), followed by the admissible
transformation; and `lem:critical-regular` restores the constant at each step.  `thm:support`
(the paragraph "Theorem minimiser (i) and (ii) on `W`") runs the same induction on a
support, with the operators of the Dirichlet domain `W°`.

This file states the outcome of the induction, the existence of the critical configuration, as
the node of the proof of `thm:minimiser` on which the minimality and the uniqueness are built
(`Core/Minimiser.lean`).

## Main definitions

* `CoreLean.WilsonLoop.HasCriticalFields`: for data regular on `W` with a constant
  `0 ≤ ε₁ ≤ a₁` there is a field critical in `𝔘_W(B ε₁) ∩ 𝔙_W(V)`.

## Main statements

* `CoreLean.WilsonLoop.exists_hasCriticalFields`: the induction of the proof of `thm:minimiser`,
  with `thm:support`, from upstream's
  `CoreLean.RetainedVariational.retained_supported_minimal_orbit` through the support bridges
  (`Core/SupportBridge.lean`).

## Implementation notes

* **The numbers** are chosen by the theorem, as in `Core/CriticalRegular.lean`; the statement is
  monotone in `M₁` and `R` (`CoreLean.WilsonLoop.HoldsOnSupportsAt.mono`) and in `a₁`
  (`CoreLean.WilsonLoop.HasCriticalFields.mono`).
* **The constant `ε₁`** is nonnegative, as in the Core (the paragraph "Constants" of the
  proof of `thm:minimiser`, and `lem:critical-regular`), and
  as in `CoreLean.WilsonLoop.CriticalOrbit`.

## References

* Core, the proof of `thm:minimiser`(i)-(iii), `lem:data-extension`, `lem:nearby-critical`,
  `lem:critical-regular`, `lem:plaquette-fields`, `lem:landau-constraint`(ii),
  `lem:current-plaquettes`, `thm:support`.
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

section Exists

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **Critical fields for regular data** on `W`, for given numbers `a₁` and `B` (the outcome of
the induction in the proof of `thm:minimiser`(i), Core, on a support by `thm:support`):
for data `V` regular on `W` with a constant `0 ≤ ε₁ ≤ a₁` there is a field critical in
`𝔘_W(B ε₁) ∩ 𝔙_W(V)`. -/
def HasCriticalFields (a₁ B : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ a₁ → IsRegularData hr D W V ε₁ →
    ∃ U : SupportField G W, IsCritical hr D W hG (B * ε₁) V U

variable {hr D W hG}

/-- `HasCriticalFields` for a smaller bound `a₁' ≤ a₁` of the regularity of the data. -/
theorem HasCriticalFields.mono {a₁ B : ℝ} (h : HasCriticalFields hr D W hG a₁ B) {a₁' : ℝ}
    (ha : a₁' ≤ a₁) : HasCriticalFields hr D W hG a₁' B :=
  fun V ε₁ hε₁₀ hε₁ hV ↦ h V ε₁ hε₁₀ (hε₁.trans ha) hV

end Exists

/-- **A critical configuration for regular data, on every support** (Core, the proof of
`thm:minimiser`(i): "The data of the truncated sequences", "The induction", "The bound at
the last step"; on a support by `thm:support`).  For a compact connected gauge group with a
logarithm radius `r_G` and a Lie input, and for `L ≥ 3`, there are numbers `M₁ = L^{eM₁}`, `R`,
`a₁ > 0` and `B ≥ 1` such that for every sequence of domains which fits `M₁` and `R`
(`DomainSeq.FitsBlock`) and every support `W` for `M₁` and `R`, data regular on `W` with a constant
`0 ≤ ε₁ ≤ a₁` have a field critical in `𝔘_W(B ε₁) ∩ 𝔙_W(V)`.  In the Core `B = B_lc`, the number of
`lem:critical-regular`, and the conditions on `a₁` are those on `a^v_1` in the proof of
`thm:minimiser`.

The proof is the induction over the truncated sequences `S_m`, `m = 0, …, k` (the Core, the
paragraph "The induction" of the proof of `thm:minimiser`):
* the data `V^{(m-1)}` of `S_{m-1}` from `V^{(m)}` by `lem:data-extension` (with a gauge
  transformation `u_m`), regular with `C'_b ε₁`;
* `m = 0`: `𝔙(V^{(0)}) = {V^{(0)}}`, the kernel of `Q` is trivial, and `lem:current-plaquettes`
  and `lem:critical-regular` place `V^{(0)}` in `𝔘(B_lc C'_b ε₁)`;
* the step: `U_{m-1} ∈ 𝔘(L³ B_lc C'_b ε₁)` for `S_m`; `lem:landau-constraint`(ii) bounds the
  constraint field `𝔟 = 𝖻(V^♭, V₀)` by `K_rep C₁ ε₁` (`lem:data-extension`(iii));
  `lem:nearby-critical` (`thm:critical`(i) through `lem:plaquette-fields`(ii), and the admissible
  transformation of `lem:admissible-explicit`(iii)) gives a critical `U'` with the data `V^♭`;
  `lem:critical-regular` and `lem:problem-covariance` give `U_m`;
* at `m = k`, `lem:critical-regular` for the data `V`, regular with `ε₁`, gives
  `U ∈ 𝔘(B_lc ε₁)`.
**The proof here** takes upstream's formalisation of `thm:minimiser`(i) on a support,
`CoreLean.RetainedVariational.retained_supported_minimal_orbit`, in the form
`exists_supportedMinimiser` (`Core/SupportedTheorems.lean`: for the block size exactly
`M₁ = L^{m₁}`, a separation `R ≥ R₂`, `10 M₁ < L^{m_𝕋}`, upstream's wide collar `R₂ M₁ a₁` and
data regular with `0 ≤ ε₁ ≤ a^v_1`, a field in `𝔘_W(B₃ ε₁)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`,
whose minimal fields are critical), and reads it on our objects: the sequence reblocked to `M₁`
(`DomainSeq.reblock`) and a support for `R₂ + 1` satisfy upstream's hypotheses for `R₂`
(`DomainSeq.Support.upstreamSupportAt`), the regular data are `SupportedRegularData`
(`DomainSeq.Support.isRegularData_iff`, for `ε₁ ≤ α_M`), the minimiser takes values in `G` and
so is one of our fields (`SupportField.range_toSupported`), in `𝔘_W(B₃ ε₁)`
(`mem_regularFields_of_supportedRegularField`) and in `𝔙_W(V)`
(`toSupported_mem_supportedDataFibre_iff`, for `B₃ ε₁ ≤ c₂`), and it is critical.  The numbers:
`M₁ = L^{m₁}` and `B = B₃` are upstream's, `R = R₂ + 1`, and `a₁ = min {a^v_1, α_M, c₂/B₃}`.

Departures from the source: the numbers `M₁`, `R` are chosen by the theorem (ledger #94); the
sequences include the condition `20 M₁ a_k < ℓ_𝕋` (#95). -/
theorem exists_hasCriticalFields {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R : ℕ) (a₁ B : ℝ), 0 < a₁ ∧ 1 ≤ B ∧
      HoldsOnSupportsAt L eM₁ R fun D W ↦ HasCriticalFields hr D W hG a₁ B := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 0, 1, 1, one_pos, le_rfl, .of_not_odd hodd⟩
  obtain ⟨m₁, R₂, aV0, aV1, B₃, -, hm₁, hR₂, haV1, hB₃, hup⟩ :=
    exists_supportedMinimiser hG G.isClosed_mats hconn hodd hL 0
  have hL₀ : 0 < L := by omega
  have hB₃₀ : 0 < B₃ := one_pos.trans_le hB₃
  refine ⟨m₁, R₂ + 1, min aV1 (min (avgDomainConst N r L) (regAvgSmallConst G r L / B₃)), B₃,
    lt_min haV1 (lt_min (avgDomainConst_pos hr.pos hL₀)
      (div_pos (regAvgSmallConst_pos G hr.pos hL₀) hB₃₀)), hB₃, ?_⟩
  intro S e he R _ D hD heM₁ W V ε₁ hε₁ hε₁a hV
  simp only [le_min_iff] at hε₁a
  obtain ⟨hε₁V, hε₁M, hε₁c⟩ := hε₁a
  -- reblock to the block size `M₁`: our support satisfies upstream's hypotheses there
  set D' := D.reblock m₁ hD.eM₁_le
  have hX := W.upstreamSupportAt hD (Nat.lt_succ_self R₂)
  have hRM := hX.two_mul_L_le (by omega)
  have hData :=
    ((W.reblock hD.eM₁_le).isRegularData_iff hr (by omega) hRM (hD.L_eq ▸ hε₁M)).1 hV
  obtain ⟨U₀, hreg, hmin, -, hcrit⟩ := hup hX hD.ten_mul_lt_toSeqDom_reblock (V.toLayer D')
    (Data.toLayer_mem D' V) ε₁ hε₁ hε₁V hData
  -- the minimiser takes values in `G`, so it is one of our fields
  obtain ⟨U, rfl⟩ : U₀ ∈ Set.range (SupportField.toSupported (G := G) (n := S.size) (D := W.sites)
      D'.toSeqDom D'.size_eq_N0) := by
    rw [SupportField.range_toSupported]
    exact hreg.1
  have hUreg := mem_regularFields_of_supportedRegularField (D := D') hG _ U hreg
  have hBε : B₃ * ε₁ ≤ regAvgSmallConst G r S.L := by
    rw [hD.L_eq]
    calc B₃ * ε₁ ≤ B₃ * (regAvgSmallConst G r L / B₃) := by gcongr
      _ = regAvgSmallConst G r L := mul_div_cancel₀ _ hB₃₀.ne'
  exact ⟨U, ⟨hUreg, (toSupported_mem_supportedDataFibre_iff (D := D') hr hRM
    (hX.supportCollar (by omega)) hG (mul_nonneg hB₃₀.le hε₁) hBε hUreg).1 hmin.1⟩, hcrit _ hmin⟩

end WilsonLoop

end CoreLean
