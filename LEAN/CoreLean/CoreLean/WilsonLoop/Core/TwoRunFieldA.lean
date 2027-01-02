module

import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
public import CoreLean.WilsonLoop.Core.SourceMapNorm
public import CoreLean.WilsonLoop.Core.TwoRunCubes

/-!
# The source, the field and the Lipschitz bound of run A

The source of run A is `Π𝔰 = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`.  Its norm near `Z(σ)` is at most a multiple
of that of `𝔰` in `Y(σ)`, hence of `γ`.  So the source term `𝔣^A = G̃^A(s)𝐉^A` is at most `Cγ`, and
the field `𝓗^A` is at most `C (‖𝔟‖_{∞,(-1)} + γ)`, as in run B.

## Main statements

* `TwoRunStep.IsParameter.fine_mem_region_of_dist`: the margin of `Y(σ)` around the enlargement of
  `Z(σ)`.
* `TwoRunStep.exists_sourceNorm_sourceMap_le_on` bounds the source map of run A on any region whose
  `5a_n`-neighbourhood in run B lies in `Y`, for small `α`.
* `TwoRunStep.exists_sourceNorm_sourceMap_le_of_α_le` bounds the source map of run A for small
  `α`, uniformly in the source of run B.
* `TwoRunStep.exists_normA_force_le`: the bound of the source term of run A.
* `TwoRunStep.exists_normA_solutionAt_sub_solutionAt_le`: the function of run A is Lipschitz in the
  data and the source term.
* `TwoRunStep.exists_normA_fieldA_le`: the bound of `𝓗^A`, for complex parameters and data in `𝔤ᶜ`.

## Implementation notes

The closedness of the gauge group is not used: the bound of `Π` is that for configurations with
unitary values (`SeqDom.IsLocalShift.exists_sourceNorm_sourceMap_le`).

## References

* Supplement `prop:two-run-parameter-fields`, `eq:divergence-source-map`, `lem:form-lift`(iv).
* Core `prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, `def:parameter-operators`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The margin of `Y(σ)` -/

section Margin

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The cubes of `𝒟` of run A have at least the scale `n` of the step. -/
theorem le_scale_of_inD {q : Cube T.A T.famA.hM T.famA.hR}
    (hq : (toDomainsDirichlet T.A T.famA.hM T.famA.hR T.famA.hD).InD q) : T.n ≤ (q.1 : ℕ) := by
  by_contra! h
  obtain ⟨ε, -, h₂, -⟩ := hq
  refine h₂ fun x _ ↦ ?_
  change _ ∈ T.A.Ω ((q.1 : ℕ) + 1)
  rw [T.Ω_eq _ h]
  exact Set.mem_univ _

/-- **The margin of `Y(σ)`** (Core `def:parameter-operators`(i)): the sites of run B within `5a_n`
of a site of run A in the enlargement of `Z(σ)` lie in `Y(σ)`.  The enlargement lies in the cubes
`□̃⁵` with `□̃⁹ ⊆ Y(σ)`, whose side is at least `12a_n`. -/
theorem IsParameter.fine_mem_region_of_dist (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ))
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * T.spacing) :
    T.shift.fine.ef z ∈ ParameterFamilies.region T.A T.m T.n Yc σ := by
  have h12 : 12 * (T.A.L : ℝ) ^ 2 ≤ ((T.A.L ^ T.A.mM : ℕ) : ℝ) := by
    have h : 12 * T.A.L ^ 2 ≤ T.A.L ^ T.A.mM :=
      calc 12 * T.A.L ^ 2 ≤ T.A.L * T.A.L ^ 2 := Nat.mul_le_mul_right _ T.twelve_le_L
        _ = T.A.L ^ 3 := by ring
        _ ≤ T.A.L ^ T.A.mM := Nat.pow_le_pow_right T.A.Lpos T.termsA.three_le
    exact_mod_cast h
  obtain ⟨q, hq, hY, hx₅⟩ := enlargement_cube T.famA.hD T.famA.hR h12 hx
  obtain ⟨q', -, h⟩ := exists_isSameCube T.famA.hD T.famB.hD T.E_eq hq
  have hside : 12 * T.spacing ≤ sM T.A q.1 :=
    mul_le_mul (by exact_mod_cast T.hM) (T.A.sp_mono (le_scale_of_inD hq)) T.spacing_pos.le
      (Nat.cast_nonneg _)
  have hx' : dist (T.A.ef x) (cubeC (S := T.A) T.famA.hM T.famA.hR (q := q)) ≤
    ((5 : ℕ) + 1) * sM T.A q.1 := hx₅
  have hz' : z ∈ enl q' 9 := (h.mem_enl_iff 9 z).2 <| by
    have := dist_triangle (T.shift.fine.ef z) (T.A.ef x)
      (cubeC (S := T.A) T.famA.hM T.famA.hR (q := q))
    have := T.spacing_pos
    push_cast at hx' ⊢
    linarith
  have := h.enl_subset_ySigma T.famA.le_top hs.centre hs.cells hY hz'
  rwa [ParameterFamilies.ySigma_eq, region_fine_succ] at this

/-- The source of run B on `Y(σ)` has norm at most `γ` (Supplement `def:two-run-step`(ii)). -/
theorem IsParameter.sourceNorm_region_le (hs : T.IsParameter Yc σ s) :
    retainedTripleSetSourceNorm (S := T.shift.fine) (ParameterFamilies.region T.A T.m T.n Yc σ)
      T.quadB.U (fun _ ↦ 1) ν.β₀ (T.quadB.K, T.quadB.ψ, T.quadB.p) ≤ T.γ :=
  (retainedTripleSetSourceNorm_mono (S := T.shift.fine) (fun _ hz ↦ hs.region_subset hz) _
    (fun _ ↦ zero_le_one) _ _).trans T.source_le

end Margin

/-! ### The source and the source term of run A -/

variable (hG ν) in
/-- **The source of run A on a region** (Supplement `eq:divergence-source-map`): for `α ≤ c`, the
norm of `Π𝔰` on `Y_A` is at most `C` times that of `𝔰` on `Y_B ⊆ Y`, if `Y_B` contains the sites of
run B within `5a_n` of the sites of run A in `Y_A`. The exponents are `β` of run A and `β₀` of
run B. -/
theorem exists_sourceNorm_sourceMap_le_on :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (𝔰 : Form2 N (SequenceAverages.N0 T.shift.fine) ×
          Form0 N (SequenceAverages.N0 T.shift.fine) × Form1 N (SequenceAverages.N0 T.shift.fine))
        (YA YB : Set (Tor (ellT T.A.L T.A.mT))), YB ⊆ T.Y →
        (∀ x z, T.A.ef x ∈ YA → dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * T.spacing →
          T.shift.fine.ef z ∈ YB) →
      retainedTripleSetSourceNorm (S := T.A) YA T.quadA.U (fun _ ↦ 1) ν.β
          (T.shift.sourceMap T.quadB.U 𝔰) ≤
        C * retainedTripleSetSourceNorm (S := T.shift.fine) YB T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰 := by
  obtain ⟨c, hc, C, hC, H⟩ := IsLocalShift.exists_sourceNorm_sourceMap_le N ν.L
  refine ⟨c, hc, C, hC, fun T hT 𝔰 YA YB hY h ↦ ?_⟩
  -- the norms read the sites of the two lattices only
  set YA' : Set (Tor (ellT T.A.L T.A.mT)) := T.A.ef '' (T.A.ef ⁻¹' YA)
  set YB' : Set (Tor (ellT T.A.L T.A.mT)) := {z | ∃ x ∈ YA', dist z x ≤ 5 * T.spacing}
  have hB (z : Site (SequenceAverages.N0 T.shift.fine)) (hz : T.shift.fine.ef z ∈ YB') :
      T.shift.fine.ef z ∈ YB := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := hz
    exact h x z hx hd
  have key := H T.shift T.L_eq T.E_eq T.n T.n_le (T.Ω_eq _ le_rfl) T.Ω_succ_eq T.quadB.U
    T.gauge.gauge YA' YB' (fun x hx z hz ↦ ⟨x, hx, hz⟩) T.α T.α_nonneg
    hT (T.curvature.mono (fun z hz ↦ hY (hB z hz)) le_rfl)
    ν.β ν.β₀ ν.β_lt_β₀.le ν.β₀_lt_one.le 𝔰
  refine (retainedTripleSetSourceNorm_mono (S := T.A) (Y₂ := YA') (fun x hx ↦ ⟨x, hx, rfl⟩) _
    (fun _ ↦ zero_le_one) _ _).trans (key.trans (mul_le_mul_of_nonneg_left ?_ hC))
  exact retainedTripleSetSourceNorm_mono (S := T.shift.fine) hB _ (fun _ ↦ zero_le_one) _ _

variable (hG ν) in
/-- **The source of run A** (Supplement `prop:two-run-parameter-fields`,
`eq:divergence-source-map`): for `α ≤ c`, the norm of `Π𝔰` on the enlargement of `Z(σ)` is at
most `C` times that of `𝔰` on `Y(σ)`, at the exponents `β` of run A and `β₀` of run B. -/
theorem exists_sourceNorm_sourceMap_le_of_α_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (𝔰 : Form2 N (SequenceAverages.N0 T.shift.fine) ×
          Form0 N (SequenceAverages.N0 T.shift.fine) × Form1 N (SequenceAverages.N0 T.shift.fine))
        (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      retainedTripleSetSourceNorm (S := T.A) (retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ))
          T.quadA.U (fun _ ↦ 1) ν.β (T.shift.sourceMap T.quadB.U 𝔰) ≤
        C * retainedTripleSetSourceNorm (S := T.shift.fine)
          (ParameterFamilies.region T.A T.m T.n Yc σ) T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰 := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_sourceNorm_sourceMap_le_on hG ν
  exact ⟨c, hc, C, hC, fun T hT 𝔰 _ _ _ hs ↦ H T hT 𝔰 _ _ (fun _ hz ↦ hs.region_subset hz)
    fun _ _ hx hz ↦ hs.fine_mem_region_of_dist hx hz⟩

variable (hG ν) in
/-- **The source of run A** (Supplement `prop:two-run-parameter-fields`,
`eq:divergence-source-map`): for `α + γ ≤ c`, the norm of `Π𝔰` on the enlargement of `Z(σ)` is at
most `C` times that of `𝔰` on `Y(σ)`, at the exponents `β` of run A and `β₀` of run B. -/
theorem exists_sourceNorm_sourceMap_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (𝔰 : Form2 N (SequenceAverages.N0 T.shift.fine) ×
          Form0 N (SequenceAverages.N0 T.shift.fine) × Form1 N (SequenceAverages.N0 T.shift.fine))
        (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      retainedTripleSetSourceNorm (S := T.A) (retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ))
          T.quadA.U (fun _ ↦ 1) ν.β (T.shift.sourceMap T.quadB.U 𝔰) ≤
        C * retainedTripleSetSourceNorm (S := T.shift.fine)
          (ParameterFamilies.region T.A T.m T.n Yc σ) T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰 := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_sourceNorm_sourceMap_le_of_α_le hG ν
  exact ⟨c, hc, C, hC, fun T hT ↦ H T ((le_add_of_nonneg_right T.γ_nonneg).trans hT)⟩

variable (hG ν) in
/-- **The source term of run A** (Supplement `prop:two-run-parameter-fields`): for `α + γ ≤ c`,
`‖G̃^A(s)𝐉^A‖_{1,β} ≤ Cγ`, by (T3) at the exponent `β`. -/
theorem exists_normA_force_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
        T.normA (T.famA.force Yc σ s T.quadA T.quadA.J).val ≤ C * T.γ := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_sourceNorm_sourceMap_le hG ν
  refine ⟨c, hc, |ν.Bs| * C, by positivity, fun T hT Yc σ s hs ↦ ?_⟩
  have hdef := hs.isDefinedAtA
  have hsource : retainedTripleSetSourceNorm (S := T.A)
      (retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) T.quadA.U (fun _ ↦ 1) ν.β
      (T.quadA.K, T.quadA.ψ, T.quadA.p) ≤ C * T.γ :=
    (H T hT (T.quadB.K, T.quadB.ψ, T.quadB.p) Yc σ s hs).trans (mul_le_mul_of_nonneg_left
      hs.sourceNorm_region_le hC)
  refine (force_bound hG (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds
    (retainedLinearisingWeight_one _ ν.θ_pos.le) (s := (T.quadA.K, T.quadA.ψ, T.quadA.p))
    (fun i j x _ ↦ ⟨hdef.lie.2.1 i j x, hdef.skew i j x⟩) (fun x _ ↦ hdef.lie.2.2.1 x)
    fun i x _ ↦ hdef.lie.2.2.2 i x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) hsource
    (sourceNorm_nonneg (S := T.A) _ _ (fun _ ↦ one_pos) _ _) (abs_nonneg _)

/-! ### The data of run A -/

/-- **The data read in run A** (Supplement `def:two-run-step`): `Z^A(σ) ⊆ Z^B(σ)`, and the common
layers have the same spacing. -/
theorem IsParameter.layerNorm_rowMap_le {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) (𝔟 : LBond T.shift.fine → Mat) :
    retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (rowsOf _ (T.shift.rowMap T.E_eq 𝔟)) ≤ T.normData Yc σ 𝔟 := by
  refine ParameterFamilies.layerNorm_rowsOf_le _ (T.normData_nonneg Yc σ 𝔟) fun c hc ↦ ?_
  have h := (retainedTripleSetLayerNorm_le (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
    (rowsOf _ 𝔟) (T.normData_nonneg Yc σ 𝔟)).1 le_rfl
    ⟨T.shift.layerBond T.E_eq c, T.zA_subset_zB hs hc⟩
  have hac : (T.shift.layerBond T.E_eq c).ac = c.ac := T.A.sp_shift c.1.1
  simpa [retainedAverageLayerWeight, rowsOf, hac, IsLocalShift.rowMap] using h

/-! ### The Lipschitz bound and the field of run A -/

variable (hG ν) in
/-- **The function of run A is Lipschitz in the data and the source term** (Core
`prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, with the weight `1`, integrated along a
segment), for data of run B in `𝔤ᶜ` at the bonds of `Z(σ)`, read in run A, and source terms, all of
the size at most `c`. -/
theorem exists_normA_solutionAt_sub_solutionAt_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ 𝔟 𝔟' : LBond T.shift.fine → Mat,
      (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟' c ∈ G.lieC) →
      T.normData Yc σ 𝔟 ≤ c → T.normData Yc σ 𝔟' ≤ c →
      ∀ 𝔣 𝔣' : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
      T.normA 𝔣.val ≤ c → T.normA 𝔣'.val ≤ c →
        T.normA ((T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟) 𝔣).val -
          (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟') 𝔣').val) ≤
            C * (T.normData Yc σ (𝔟 - 𝔟') + T.normA (𝔣 - 𝔣').val) := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h₀ | h
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h₀.false T).elim⟩
  obtain ⟨T₀⟩ := h
  have ha := T₀.a₅_pos
  have hC := T₀.C₁₉_nonneg
  set E := ν.C₁₉ * Real.exp (16 * ν.κfam) with hE
  have hE₀ : 0 ≤ E := by positivity
  -- the threshold `c = a₅ / (8(E + 1))` makes the data and the source terms small
  have hc : 0 < ν.a₅ / (8 * (E + 1)) := by positivity
  have hc₁ : (E + 1) * (ν.a₅ / (8 * (E + 1))) = ν.a₅ / 8 := by field_simp
  refine ⟨ν.a₅ / (8 * (E + 1)), hc, ν.C₁₉ * Real.exp (112 * ν.κfam), by positivity, ?_⟩
  intro T Yc σ s hs 𝔟 𝔟' h𝔟 h𝔟' hle hle' 𝔣 𝔣' h𝔣 h𝔣'
  have hmem {𝔠 : LBond T.shift.fine → Mat} (h𝔠 : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔠 c ∈ G.lieC)
      (c : LBond T.A) (hcA : c.1.2.1 ∈ T.zA Yc σ) : T.shift.rowMap T.E_eq 𝔠 c ∈ G.lieC :=
    h𝔠 _ (T.zA_subset_zB hs hcA)
  have hdata {𝔠 : LBond T.shift.fine → Mat} (h : T.normData Yc σ 𝔠 ≤ ν.a₅ / (8 * (E + 1))) :
      T.famA.C₁₉ * Real.exp (16 * ν.κfam) * retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ)
        (fun _ ↦ 1) (rowsOf _ (T.shift.rowMap T.E_eq 𝔠)) < T.famA.a₅ := by
    rw [T.numA.a₅_eq, T.numA.C₁₉_eq]
    have := mul_le_mul_of_nonneg_left ((hs.layerNorm_rowMap_le 𝔠).trans h) hE₀
    nlinarith
  have hforce {𝔤' : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ)}
      (h : T.normA 𝔤'.val ≤ ν.a₅ / (8 * (E + 1))) :
      landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) 𝔤'.val < T.famA.a₅ / 4 := by
    rw [T.numA.a₅_eq]
    have := (retainedTripleResponseNorm_field_le (S := T.A) _ _ (fun _ ↦ one_pos) _ _).trans h
    nlinarith
  have key := ParameterFamilies.response_solutionAt_sub_le hs.isDefinedAtA (hmem h𝔟) (hmem h𝔟')
    (hdata hle) (hdata hle') (hforce h𝔣) (hforce h𝔣')
    (retainedLinearisingWeight_one _ (half_pos T.famA.hθ).le)
  rw [T.numA.C₁₉_eq, T.numA.β_eq] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hs.layerNorm_rowMap_le (𝔟 - 𝔟')) le_rfl) (by positivity))

variable (hG ν) in
/-- **The source term and the field of run A** (Supplement `prop:two-run-parameter-fields`; Core
`eq:triple-fixed-bounds`): for `α + γ ≤ c`, complex parameters, and data in `𝔤ᶜ` at the bonds of
`Z(σ)` with `‖𝔟‖_{∞,(-1)} ≤ c`, the source term is at most `Cγ` and
`‖𝓗^A‖_{1,β} ≤ C (‖𝔟‖_{∞,(-1)} + γ)`. -/
theorem exists_normA_fieldA_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c →
        T.normA (T.famA.force Yc σ s T.quadA T.quadA.J).val ≤ C * T.γ ∧
        T.normA (T.fieldA Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normA_force_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_solutionAt_sub_solutionAt_le hG ν
  refine ⟨min c₁ (c₂ / (C₁ + 1)), by positivity, C₁ + C₂ * (1 + C₁), by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 hs h𝔟 hle
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  have hc : c₂ / (C₁ + 1) ≤ c₂ := div_le_self hc₂.le (by linarith)
  have hforce := H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs
  have hγc : (C₁ + 1) * T.γ ≤ c₂ := by
    rw [← le_div_iff₀' (by positivity)]
    linarith [T.α_nonneg, min_le_right c₁ (c₂ / (C₁ + 1))]
  have h0 : T.normData Yc σ 0 = 0 := retainedTripleSetLayerNorm_zero (S := T.shift.fine) _ _
  have h0' : T.normA (0 : Form1 N (SequenceAverages.N0 T.A)) ≤ 0 := by
    simpa [normA] using retainedTripleResponseNorm_smul_le (S := T.A) T.quadA.U (fun _ ↦ 1) ν.β 0 0
  have key := H₂ T Yc σ s hs 𝔟 0 h𝔟 (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    (hle.trans ((min_le_right _ _).trans hc)) (h0.trans_le hc₂.le)
    (T.famA.force Yc σ s T.quadA T.quadA.J) 0 (hforce.trans (by linarith)) (h0'.trans hc₂.le)
  have hzero : T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 0) 0 = 0 :=
    hs.isDefinedAtA.solutionAt_zero
  rw [hzero, ZeroMemClass.coe_zero, sub_zero, sub_zero, sub_zero] at key
  refine ⟨hforce.trans (mul_le_mul_of_nonneg_right ?_ hγ), key.trans ?_⟩
  · have : 0 ≤ C₂ * (1 + C₁) := by positivity
    linarith
  · calc C₂ * (T.normData Yc σ 𝔟 + T.normA (T.famA.force Yc σ s T.quadA T.quadA.J).val)
        ≤ C₂ * (T.normData Yc σ 𝔟 + C₁ * T.γ) := by gcongr
      _ ≤ C₂ * ((1 + C₁) * (T.normData Yc σ 𝔟 + T.γ)) := by
          gcongr
          nlinarith [mul_nonneg hC₁ hd]
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          linarith

end CoreLean.WilsonLoop.TwoRunStep
