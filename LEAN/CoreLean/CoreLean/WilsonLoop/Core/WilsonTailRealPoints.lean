module

public import CoreLean.WilsonLoop.Core.BoxPairConfigNear
public import CoreLean.WilsonLoop.Core.CentredMinimiserPairBound
public import CoreLean.WilsonLoop.Core.WilsonTailBox

/-!
# The hypotheses of the Wilson tail at the real points of a polydisc

The brackets of `lem:wilson-tail-complex` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) are
bounded by those of `lem:wilson-tail` at the real data in polydiscs about the data at the base
(`Core/CentredMinimiserSlice.lean`).  The hypotheses of the real lemma have to hold at all these
real data.  They are values in `G`, the regularity is a part of
`DomainSeq.IsMinimiserPolydisc`, and this file has the third hypothesis, the comparison on the
shell: if the data at the base differ there by a factor `exp(iB)` with `‖B‖ ≤ b`, and the real data
are moves of them by at most `ρ`, then the real data differ by a factor `exp(iB')` with
`‖B'‖ ≤ 2(4ρ + b)`.

With it a bracket of the Wilson tail at complex data is bounded by the bound of the bracket for real
data, with a quarter of the rate.

## Main statements

* `CoreLean.WilsonLoop.Label.IsWilsonTailData.of_isRealPairNear`
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonBracket_sub_le_of_real`

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:component-hypotheses`(ii),
  `lem:logarithm`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **The deviation of a small real move** (Core, `lem:logarithm`): if the field `V'` is a move of
the field `V` by at most `ε ≤ 1`, then `‖V'(b)V(b)⁻¹ - 1‖ ≤ 2ε`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.bondDeviation_le {n : ℕ}
    {T : Finset (Fin 4 × Site n)} {V V' : GField G n} {ε : ℝ}
    (h : G.IsMoveOn T V.toConfig ε V'.toConfig) (hε : ε ≤ 1) {b : Fin 4 × Site n} (hb : b ∈ T) :
    bondDeviation V' V b ≤ ENNReal.ofReal (2 * ε) := by
  rw [bondDeviation_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (h.norm_mul_inv_sub_one_le hε hb)

/-- A site of the layer `n` lies in `Ω_n` (Core, `eq:layers`). -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.mem_Ω_of_sc_eq {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R n : ℕ} {D : DomainSeq S e he R} {x : Site S.size}
    (h : D.toDomSeq.sc x = n) : x ∈ D.Ω n :=
  D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff _ _).2 h.ge)

/-- **The straight continuation of a small move** (Core, `lem:chain-transport`(iii)): if the field
`V'` is a move of `V` by at most `η ≤ 1` on the bonds of `T^{(n)}` in a union `Z` of cells, then
`M^i(Q^{s*}_nV')` and `M^i(Q^{s*}_nV)`, `i ≤ n`, have the deviation at most `2η` at the bonds in
`Z`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.bondDeviation_cubeData_le {N : ℕ} {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {C : CubeSystem}
    {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)} (hZ : (C.cells n hn).IsUnion Z)
    {V V' : GField G (C.cellNum n)} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (h : G.IsMoveOn (C.bondsWithin n hn Z) V.toConfig η V'.toConfig) {i : ℕ} (hi : i ≤ n)
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ C.bondsWithin i (hi.trans hn) Z) :
    bondDeviation (cubeData C hr n hn V' i) (cubeData C hr n hn V i) c ≤
      ENNReal.ofReal (2 * η) := by
  refine GaugeGroup.IsMoveOn.bondDeviation_le (T := C.bondsWithin i (hi.trans hn) Z) ?_ hη₁ hc
  have := h.complexStraightData hG hη hZ hi
  rwa [← toComplex_cubeData_apply hr C hn _ hi, ← toComplex_cubeData_apply hr C hn _ hi] at this

/-- **A bond value from the deviation** (Core, `lem:logarithm`): if `‖V'(b)V(b)⁻¹ - 1‖ ≤ t` with `t`
at most the radius of the logarithm, then `V'(b) = exp(iB)V(b)` with `B ∈ 𝔤`, `‖B‖ ≤ 2t`. -/
theorem exists_eq_expChart_mul_of_bondDeviation_le {n : ℕ} {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {V V' : GField G n} {b : Fin 4 × Site n} {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (h : bondDeviation V' V b ≤ ENNReal.ofReal t) :
    ∃ B : LieSpace hG, ‖LieSpace.val B‖ ≤ 2 * t ∧ V' b.1 b.2 = LieSpace.expChart B * V b.1 b.2 := by
  replace h := (bondDeviation_le_ofReal_iff ht).1 h
  refine ⟨LieSpace.logChart hG (V' b.1 b.2 * (V b.1 b.2)⁻¹), ?_, ?_⟩
  · refine (LieSpace.norm_val_logChart_le hG hr (h.trans htr)).trans ?_
    exact mul_le_mul (by linarith [Real.pi_lt_four]) h (norm_nonneg _) (by norm_num)
  · rw [LieSpace.expChart_logChart hG hr (h.trans htr), inv_mul_cancel_right]

namespace Label

variable [CompactSpace G.carrier] {r : ℝ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {e₁ e₂ R₁ R₂ : ℕ} {he₁ : e₁ ≤ C.mT} {he₂ : e₂ ≤ C.mT}

/-- **The straight continuation at real data near those of the base** (Core,
`lem:wilson-tail-complex`, `lem:chain-transport`(iii)): let `V₁'`, `V₂'` be real data within `ρ ≤ 1`
of `V₀₁`, `V₀₂` on sets of bonds, of which the first contains the bonds of `T^{(n)}` in a union `Z`
of cells.  If at a bond in `Z` of a lower layer `V₀₂` is within `b` of the straight continuation of
`V₀₁` from the order `n`, then `V₂'` is within `4ρ + b` of that of `V₁'`. -/
theorem _root_.CoreLean.WilsonLoop.IsRealPairNear.bondDeviation_cubeData_le (hG : G.LieInput)
    {V₀₁ V₀₂ V₁' V₂' : Data G C.toScales} {V₁ V₂ : ComplexData N C.toScales} {ρ b : ℝ}
    {T₁ T₂ : ∀ i, i ≤ C.k → Finset (Fin 4 × Site (C.cellNum i))}
    (hV : IsRealPairNear T₁ T₂ V₀₁ V₀₂ V₁ V₂ ρ V₁' V₂') (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1) (hb : 0 ≤ b)
    {hn : n ≤ C.k} {Z : Finset (Site C.size)} (hZ : (C.cells n hn).IsUnion Z)
    (hT₁ : C.bondsWithin n hn Z ⊆ T₁ n hn) {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ C.bondsWithin i hi Z) (hT₂ : c ∈ T₂ i hi)
    (h : bondDeviation (V₀₂ i) (cubeData C hr n hn (V₀₁ n) i) c ≤ ENNReal.ofReal b) :
    bondDeviation (V₂' i) (cubeData C hr n hn (V₁' n) i) c ≤ ENNReal.ofReal (4 * ρ + b) := by
  have k₁ := GaugeGroup.IsMoveOn.bondDeviation_cubeData_le hr hG hZ hρ₀ hρ
    ((hV.move_left n hn).mono hT₁ le_rfl) hin hc
  rw [bondDeviation_comm] at k₁
  refine (bondDeviation_le_add _ _ _ c).trans ((add_le_add
    ((hV.move_right i hi).bondDeviation_le hρ hT₂)
    ((bondDeviation_le_add _ _ _ c).trans (add_le_add h k₁))).trans_eq ?_)
  rw [← ENNReal.ofReal_add hb (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1
  ring

/-- **The condition of the Wilson tail at real data near those of the base** (Core,
`lem:wilson-tail-complex`): let the data `V₀₁`, `V₀₂` satisfy the condition with the discrepancy `b`
on the shell, and let `V₁'`, `V₂'` be real data within `ρ ≤ 1` of them on sets of bonds which
contain those of the layers in the supports.  If they are regular with the constant `2a`, then they
satisfy the condition with `a` and the discrepancy `2(4ρ + b)`. -/
theorem IsWilsonTailData.of_isRealPairNear {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
    {D₂ : DomainSeq C.toScales e₂ he₂ R₂} {W₁ W₂ : Finset (Site C.size)}
    {V₀₁ V₀₂ V₁' V₂' : Data G C.toScales} {V₁ V₂ : ComplexData N C.toScales} {aStar a b ρ : ℝ}
    (h : ℓ.IsWilsonTailData X hr hG aStar b D₁ D₂ W₁ W₂ V₀₁ V₀₂)
    {T₁ T₂ : ∀ i, i ≤ C.k → Finset (Fin 4 × Site (C.cellNum i))}
    (hT₁ : ∀ i (hi : i ≤ C.k), D₁.layerBonds i hi ∩ C.bondsWithin i hi W₁ ⊆ T₁ i hi)
    (hT₂ : ∀ i (hi : i ≤ C.k), D₂.layerBonds i hi ∩ C.bondsWithin i hi W₂ ⊆ T₂ i hi)
    (hV : IsRealPairNear T₁ T₂ V₀₁ V₀₂ V₁ V₂ ρ V₁' V₂') (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1)
    (hr' : 4 * ρ + b ≤ r) (h₁ : IsRegularData hr D₁ W₁ V₁' (2 * a))
    (h₂ : IsRegularData hr D₂ W₂ V₂' (2 * a)) :
    ℓ.IsWilsonTailData X hr hG a (2 * (4 * ρ + b)) D₁ D₂ W₁ W₂ V₁' V₂' where
  regular_left := h₁
  regular_right := h₂
  nonneg := by linarith [h.nonneg]
  close i hi c hc₁ hc₂ hw₁ hw₂ hs := by
    have hb := h.nonneg
    obtain ⟨B, hB, e⟩ := h.close i hi c hc₁ hc₂ hw₁ hw₂ hs
    refine exists_eq_expChart_mul_of_bondDeviation_le hr hG (by linarith) hr' ?_
    have k₁ := (hV.move_left i hi).bondDeviation_le hρ (hT₁ i hi (mem_inter.2 ⟨hc₁, hw₁⟩))
    have k₂ := (hV.move_right i hi).bondDeviation_le hρ (hT₂ i hi (mem_inter.2 ⟨hc₂, hw₂⟩))
    have k₀ : bondDeviation (V₀₂ i) (V₀₁ i) c ≤ ENNReal.ofReal b :=
      (bondDeviation_le_of_apply_eq_expChart_mul (g := 1) (X := B) (by rw [one_smul, e])).trans
        (ENNReal.ofReal_le_ofReal (by simpa using hB))
    rw [bondDeviation_comm] at k₁
    refine (bondDeviation_le_add _ _ _ c).trans ((add_le_add k₂
      ((bondDeviation_le_add _ _ _ c).trans (add_le_add k₀ k₁))).trans_eq ?_)
    rw [← ENNReal.ofReal_add hb (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

end Label

open SupportField

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **A bracket of the Wilson tail at complex data, from the bracket at real data** (Core,
`lem:wilson-tail-complex`, `lem:holomorphic-estimates`(v)): there are `c > 0`, `C ≥ 1` and `ϱ`,
depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following
property for `M_c ≥ ϱ`.  Let `V₁`, `V₂` be complex data within `C_dε`, `0 < ε ≤ c`, of data `V₀₁`,
`V₀₂`, which are regular with the constant `ε` for two sequences and supports
(`DomainSeq.IsCentredMinimiserNear`) and satisfy the condition of the Wilson tail on the shell with
`b ≤ ε`.  Let `w`, `|w| ≤ w₀`, be a weight of plaquettes which lie in both supports and are based in
`Q`, and let `w₀ ∑_{x ∈ Q} (a₀/a_i)⁴ ≤ s` for the layers `i` of `x` in both sequences.

If for all real data within `4C_dε` of `V₀₁`, `V₀₂` which agree where the given data do
(`IsRealPairNear`), and which satisfy the hypothesis of the Wilson tail with `a_⋆ = b = Cε`
(`Label.IsWilsonTailData`), the bracket of the minimal configurations in the axial gauge is at most
`A g⁻² s ε² e^{-4x}`, then that of the minimisers at `V₁` and `V₂` is at most
`C (1 + A) g⁻² s ε² e^{-x}`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonBracket_sub_le_of_real
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {eMc : ℕ}, ϱ ≤ (L : ℝ) ^ eMc →
    ∀ {𝒞 : CubeSystem} {he : eMc ≤ 𝒞.mT} {D₁ D₂ : DomainSeq 𝒞.toScales eMc he 27}
      {W₁ W₂ : Finset (Site 𝒞.size)}
      {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {ε : ℝ}, 0 < ε → ε ≤ c →
    ∀ {V₀₁ V₀₂ : Data G 𝒞.toScales} {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales}
      {V₁ V₂ : ComplexData N 𝒞.toScales},
      D₁.IsCentredMinimiserNear K Kd hr hG W₁ T₁ ε V₀₁ Z₁ V₁ →
      D₂.IsCentredMinimiserNear K Kd hr hG W₂ T₂ ε V₀₂ Z₂ V₂ →
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {X : Finset (𝒞.pi n ℓ.ord_le).Idx} {aStar b : ℝ}, b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b D₁ D₂ W₁ W₂ V₀₁ V₀₂ →
    ∀ {w : Site 𝒞.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ} {Q : Finset (Site 𝒞.size)}, 0 ≤ w₀ →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Q ∧ |w p| ≤ w₀ ∧
        plaqCorners p.1 p.2.1 p.2.2 ⊆ W₁ ∧ plaqCorners p.1 p.2.1 p.2.2 ⊆ W₂) →
    ∀ {s : ℝ}, w₀ * ∑ x ∈ Q, (𝒞.spacing 0 / 𝒞.spacing (D₁.toDomSeq.sc x)) ^ 4 ≤ s →
      w₀ * ∑ x ∈ Q, (𝒞.spacing 0 / 𝒞.spacing (D₂.toDomSeq.sc x)) ^ 4 ≤ s →
    ∀ {A x : ℝ}, 0 ≤ A → 0 ≤ x → ∀ g : ℝ,
      (∀ V₁' V₂' : Data G 𝒞.toScales,
        IsRealPairNear T₁ T₂ V₀₁ V₀₂ V₁ V₂ (4 * (Kd.Cd * ε)) V₁' V₂' →
        ℓ.IsWilsonTailData X hr hG (C * ε) (C * ε) D₁ D₂ W₁ W₂ V₁' V₂' →
        ∀ U₁ U₂ : GField G 𝒞.size,
          IsMinimal hr D₁ W₁ hG K.a₀v V₁' (restrict W₁ U₁) →
          IsMinimal hr D₂ W₂ hG K.a₀v V₂' (restrict W₂ U₂) →
          D₁.IsAxialGaugeOn W₁ (TransportRule.mean 𝒞.toScales hr hG) hr V₁' (restrict W₁ U₁) →
          D₂.IsAxialGaugeOn W₂ (TransportRule.mean 𝒞.toScales hr hG) hr V₂' (restrict W₂ U₂) →
          ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U₁.toConfig - plaquetteAction w U₂.toConfig)‖ ≤
            A * (g ^ 2)⁻¹ * s * ε ^ 2 * Real.exp (-(4 * x))) →
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w (D₁.centredMinimiser hG W₁ Z₁ V₁) -
          plaquetteAction w (D₂.centredMinimiser hG W₂ Z₂ V₂))‖ ≤
        C * (1 + A) * (g ^ 2)⁻¹ * s * ε ^ 2 * Real.exp (-x) := by
  obtain ⟨c₀, C₀, ϱ, hc₀, hC₀, H⟩ := hS.exists_norm_plaquetteActionOn_sub_le_of_real hK
  have hCd := Kd.one_le_Cd
  have hr₀ := hr.pos
  refine ⟨min c₀ (min (1 / (4 * Kd.Cd)) (r / (16 * Kd.Cd + 1))), max C₀ (32 * Kd.Cd + 2), ϱ,
    by positivity, le_max_of_le_left hC₀, ?_⟩
  intro eMc hϱ 𝒞 he D₁ D₂ W₁ W₂ T₁ T₂ ε hε hεc V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ hV₁ hV₂ n ℓ X aStar b hb hdata
    w w₀ Q hw₀ hw s hs₁ hs₂ A x hA hx g hreal
  obtain ⟨h₀, h₁⟩ := le_min_iff.1 hεc
  obtain ⟨h₁, h₂⟩ := le_min_iff.1 h₁
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  have hmT : 2 ≤ 𝒞.mT := by
    have := 𝒞.eM₂_add_two_le
    have := 𝒞.eM_le_mT
    omega
  have hϱ' : ϱ ≤ ((27 * 𝒞.L ^ eMc : ℕ) : ℝ) := by
    rw [hV₁.fits.L_eq]
    refine hϱ.trans ?_
    push_cast
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) eMc]
  have hs₀ : 0 ≤ s := (mul_nonneg hw₀ (sum_nonneg fun x _ ↦ by positivity)).trans hs₁
  have hon (U : Config N 𝒞.size) : plaquetteAction w U = plaquetteActionOn (W₁ ∩ W₂) w U := by
    rw [plaquetteActionOn_eq_plaquetteAction_ite, ← plaquetteAction_ite_of_mem (w := w)
      (Pl := {p | plaqCorners p.1 p.2.1 p.2.2 ⊆ W₁ ∩ W₂}) fun p hp h0 ↦ mem_filter.2
        ⟨mem_univ _, subset_inter (hw p hp h0).2.2.1 (hw p hp h0).2.2.2⟩]
    simp only [mem_filter, mem_univ, true_and]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hg₀ : 0 < (g ^ 2)⁻¹ := by positivity
  have key := H hmT hϱ' hϱ' hε h₀ hV₁ hV₂ (Y := W₁ ∩ W₂) (Q := Q) inter_subset_left
    inter_subset_right (ζ := w) (s := s) hw₀ (fun p hp ↦ ?_)
    (fun p hp h0 ↦ (hw p (mem_plaquettesIn.1 hp).1 h0).1) hs₁ hs₂ hA hx
    fun V₁' V₂' hnear hr₁ hr₂ U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ ?_
  · rw [hon, hon, norm_mul, Complex.norm_of_nonneg hg₀.le]
    refine (mul_le_mul_of_nonneg_left key hg₀.le).trans ?_
    calc _ = C₀ * (1 + A) * (g ^ 2)⁻¹ * s * ε ^ 2 * Real.exp (-x) := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_left _ _
  · by_cases h0 : w p = 0
    · rw [h0, abs_zero]
      exact hw₀
    · exact (hw p (mem_plaquettesIn.1 hp).1 h0).2.1
  · have hle : C₀ * ε ≤ 2 * (max C₀ (32 * Kd.Cd + 2) * ε) := by
      nlinarith [le_max_left C₀ (32 * Kd.Cd + 2)]
    have hle' : 2 * (4 * (4 * (Kd.Cd * ε)) + b) ≤ max C₀ (32 * Kd.Cd + 2) * ε := by
      nlinarith [le_max_right C₀ (32 * Kd.Cd + 2)]
    have h := hreal V₁' V₂' hnear ((hdata.of_isRealPairNear hV₁.layerBonds_subset
      hV₂.layerBonds_subset hnear (by positivity) (by linarith) (by linarith) (hr₁.mono hle)
      (hr₂.mono hle)).mono le_rfl hle') U₁ U₂ hU₁ hU₂ hax₁ hax₂
    rw [norm_mul, Complex.norm_of_nonneg hg₀.le, hon, hon] at h
    refine le_of_mul_le_mul_left (h.trans_eq ?_) hg₀
    ring

end CoreLean.WilsonLoop
