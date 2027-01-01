module

public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.LayerChains
public import CoreLean.WilsonLoop.Core.LinkMove

/-!
# The transformation of the data at the boundary bonds of a link

In `lem:chain-link` the data at the boundary bonds are the averages of the gauged move `𝒢(𝐇; 𝐔)` of the given sequence.  The
function `υ` on the points of `𝐁'` is the transformation of this gauged move at the ends of the boundary bonds, and `1` at the
other points.  The configuration `𝐔 = e^{ia₀𝔄}W₀`, `W₀ = e^{ia₀𝐒₀}U`, is the move of the reference field by the form of the
product of `𝔄` and `𝐒₀`, so that `υ` is bounded by the field `𝐇` on the block of the given sequence.

The transformation of the gauged move in Lean keeps the transports of its base (`GaugedMove`, "The normalisation").  So its
bound needs no gauge condition on `𝐔`, and it contains the field `𝐇` only.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.isComplexMoveOn_before`: the conditions of the move of `𝐔` by `𝐇`.
* `CoreLean.WilsonLoop.LocalisedSetting.linkDataFactor`: the function `υ`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_linkDataFactor_eq_expU`: `υ = e^{iλ}` with `λ` bounded by `𝐇`, `eq:link-move`.

## References

* Core `lem:chain-link`, `eq:link-move`, `eq:link-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The configuration before a link and its field `𝐇` satisfy the conditions of a gauged move** on a set `T ⊆ Y' ∩ Ω_j`, in
the unit `a_j` (Core, `lem:chain-link`, the transformation of the move). -/
theorem isComplexMoveOn_before {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {βd t τ₀ s m ρ : ℝ}
    {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U) (ht : 0 ≤ t) (htρ : t ≤ ρ) {J : LinkArgument N S}
    (hB : IsBaseRep 𝔖 hG βd τ₀ (U.extend 1).toConfig J.form J.config)
    (hA : ∀ b ∈ bondsIn 𝔖.X, J.fluctuation b.1 b.2 ∈ G.lieC) (hH : ∀ b ∈ bondsIn 𝔖.X, J.outer b.1 b.2 ∈ G.lieC)
    (hAs : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt z) z ≤ s) (hs : s ≤ 1 / 256)
    (hτ : τ₀ ≤ 1 / 256) (hsρ : 2 * (s + τ₀) ≤ ρ) {T : Finset (Site S.size)} (hTY : T ⊆ 𝔖.Y) {j : ℕ} (hj : j ≤ S.k)
    (hTj : T ⊆ 𝔖.D.Ω j)
    (hHm : ∀ z ∈ T, unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt z) z ≤ m) :
    IsComplexMoveOn G ρ m (S.spacing j) T (U.extend 1) (movedForm (S.spacing 0) J.fluctuation J.form) J.outer 1
      J.before := by
  have hTX : T ⊆ 𝔖.X := hTY.trans 𝔖.Y_subset_X
  have ha₀ : S.spacing 0 ≤ S.spacing j := S.spacing_monotone (Nat.zero_le j)
  have haj (z : Site S.size) (hz : z ∈ T) : S.spacing j ≤ 𝔖.D.spacingAt z :=
    S.spacing_monotone ((𝔖.D.toDomSeq.mem_iff z j).1 (hTj hz))
  have hval {c : Form1 N S.size} {q : ℝ} {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn T)
      (h : unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt b.2) b.2 ≤ q) : S.spacing j * ‖c b.1 b.2‖ ≤ q :=
    (mul_le_mul_of_nonneg_right (haj b.2 (mem_bondsIn.1 hb).1) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (𝔖.D.spacingAt_pos b.2).le b.1).trans h)
  have h𝔄 (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : S.spacing j * ‖J.fluctuation b.1 b.2‖ ≤ s :=
    hval hb (hAs b.2 (hTY (mem_bondsIn.1 hb).1))
  have hform (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : S.spacing j * ‖J.form b.1 b.2‖ ≤ τ₀ :=
    hval hb (hB.unitNorm_le b.2 (hTY (mem_bondsIn.1 hb).1))
  have hsmall {X : Matrix (Fin N) (Fin N) ℂ} {q : ℝ} (h : S.spacing j * ‖X‖ ≤ q) : S.spacing 0 * ‖X‖ ≤ q :=
    (mul_le_mul_of_nonneg_right ha₀ (norm_nonneg X)).trans h
  refine ⟨fun q hq ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ⟨?_, ?_⟩, fun b hb ↦ ⟨hH b (bondsIn_mono hTX hb), ?_⟩,
    fun z _ ↦ one_mem _, fun z _ X ↦ ?_⟩
  · have hq' : plaqCorners q.1 q.2.1 q.2.2 ⊆ 𝔖.X ∩ 𝔖.D.Ω j := (mem_plaquettesIn.1 hq).2.trans fun z hz ↦
      Finset.mem_inter.2 ⟨hTX hz, hTj hz⟩
    exact (plaqDev_extend_le_of_mem_regularFields 𝔖.D hG ht hU.mem_regularFields 1 hj hq').trans
      (mul_le_mul_of_nonneg_right htρ (sq_nonneg _))
  · have h₁ := expU_movedForm (A := J.fluctuation) (A' := J.form) (μ := b.1) (x := b.2)
      ((hsmall (h𝔄 b hb)).trans_lt (by linarith only [hs])) ((hsmall (hform b hb)).trans_lt (by linarith only [hτ]))
    have h₂ := hB.eq b (bondsIn_mono hTX hb)
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation b.1 b.2) * J.config b.1 b.2 =
      1 * (expU (Complex.I • (S.spacing 0 : ℂ) • movedForm (S.spacing 0) J.fluctuation J.form b.1 b.2) *
        (U.extend 1).toConfig b.1 b.2) * 1⁻¹
    rw [inv_one, mul_one, one_mul, smul_smul, h₁, h₂, mul_assoc]
    rfl
  · exact movedForm_mem_lieC hG (hA b (bondsIn_mono hTX hb)) (hB.form_mem b (bondsIn_mono hTX hb))
      ((hsmall (h𝔄 b hb)).trans (by linarith only [hs])) ((hsmall (hform b hb)).trans (by linarith only [hτ]))
  · exact (mul_norm_movedForm_le (S := S) ha₀ (h𝔄 b hb) (hform b hb) hs hτ).trans hsρ
  · exact hval hb (hHm b.2 (mem_bondsIn.1 hb).1)
  · rw [Pi.one_apply, inv_one, Ad_one]
    exact ⟨by linarith only [norm_nonneg X], by linarith only [norm_nonneg X]⟩

/-! ### The function `υ` -/

section Factor

variable [NeZero R]

open Classical in
/-- **The function `υ` of a link** (Core, `lem:chain-link`), as a function of the sites read at the points of `𝐁'`: the
transformation of the gauged move `𝒢(𝐇; 𝐔)` of the given sequence at the ends of the boundary bonds, and `1` at the other
points. -/
def linkDataFactor (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y₀ : Finset (Site S.size)) (J : LinkArgument N S)
    (z : Site S.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if ∃ (i : ℕ) (hi : i ≤ S.k), ∃ b ∈ 𝔖.boundaryBonds n Y₀ i hi,
      (S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z then
    𝔖.D.moveGauge J.outer J.before z else 1

variable {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)} {J : LinkArgument N S}

/-- `υ = 1` at the points which are not ends of boundary bonds. -/
theorem linkDataFactor_eq_one {z : Site S.size} (h : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi,
    (S.cells i hi).centre b.2 ≠ z ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ≠ z) : 𝔖.linkDataFactor n Y₀ J z = 1 :=
  ite_eq_right fun ⟨i, hi, b, hb, hz⟩ ↦ hz.elim (h i hi b hb).1 (h i hi b hb).2

/-- `υ` at the first end of a boundary bond. -/
theorem linkDataFactor_fst {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) :
    𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre b.2) = 𝔖.D.moveGauge J.outer J.before ((S.cells i hi).centre b.2) :=
  ite_eq_left ⟨i, hi, b, hb, Or.inl rfl⟩

/-- `υ` at the second end of a boundary bond. -/
theorem linkDataFactor_snd {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) :
    𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre (b.2 + unit _ b.1)) =
      𝔖.D.moveGauge J.outer J.before ((S.cells i hi).centre (b.2 + unit _ b.1)) :=
  ite_eq_left ⟨i, hi, b, hb, Or.inr rfl⟩

omit [NeZero R] in
/-- The sites of a cell of the scale `j(w)` of a site `w` lie in the block of `w` and have the scale `j(w)`. -/
theorem bc_eq_of_mem_sites {w z : Site S.size}
    (hz : z ∈ (S.cells (𝔖.D.toDomSeq.sc w) (𝔖.D.toDomSeq.sc_le w)).sites
      ((S.cells (𝔖.D.toDomSeq.sc w) (𝔖.D.toDomSeq.sc_le w)).cubeOf w)) :
    bc 𝔖.D.toDomSeq z = bc 𝔖.D.toDomSeq w ∧ 𝔖.D.toDomSeq.sc z = 𝔖.D.toDomSeq.sc w := by
  have h₁ := CubeGrid.mem_sites.1 hz
  have h₂ : 𝔖.D.toDomSeq.sc z = 𝔖.D.toDomSeq.sc w :=
    ((𝔖.D.cubeOf_mem_layer_iff (x := z) (hj := 𝔖.D.toDomSeq.sc_le w)).1
      (h₁ ▸ (𝔖.D.cubeOf_mem_layer_iff (x := w) (hj := 𝔖.D.toDomSeq.sc_le w)).2 rfl)).symm
  refine ⟨?_, h₂⟩
  rw [𝔖.D.bc_eq_centre_of_sc_eq h₂ (𝔖.D.toDomSeq.sc_le w), h₁, ← 𝔖.D.bc_toDomSeq_eq_centre_cubeOf w]

/-- **The transformation of the gauged move at a site** (Core, `eq:link-move`): `e^{iλ}` with `λ` in `𝔤^c` and
`‖λ‖ ≤ C m`, if `N(𝐇; ·) ≤ m` on the block of the given sequence. -/
theorem exists_moveGauge_before_eq_expU [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 256 ∧ 0 < C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e →
      ∀ {βd t τ₀ s m : ℝ} {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ρ →
      ∀ {J : LinkArgument N S}, IsBaseRep 𝔖 hG βd τ₀ (U.extend 1).toConfig J.form J.config →
        (∀ b ∈ bondsIn 𝔖.X, J.fluctuation b.1 b.2 ∈ G.lieC) → (∀ b ∈ bondsIn 𝔖.X, J.outer b.1 b.2 ∈ G.lieC) →
        (∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt z) z ≤ s) → s ≤ ρ → τ₀ ≤ ρ →
      ∀ {w : Site S.size}, (∀ z, bc 𝔖.D.toDomSeq z = bc 𝔖.D.toDomSeq w → z ∈ 𝔖.Y) → 0 ≤ m → m ≤ ρ →
        (∀ z, bc 𝔖.D.toDomSeq z = bc 𝔖.D.toDomSeq w →
          unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt z) z ≤ m) →
        ∃ l ∈ G.lieC, ‖l‖ ≤ C * m ∧ 𝔖.D.moveGauge J.outer J.before w = expU (Complex.I • l) := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := DomainSeq.exists_moveGauge_eq_expU (N := N) (G := G) hG L
  refine ⟨min (ρ / 4) (1 / 256), C, by positivity, min_le_right _ _, hC, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL h11 hmT hRM βd t τ₀ s m U hU ht htρ J hB hA hH hAs hs hτ w hwY hm hmρ hHm
  simp only [le_min_iff] at htρ hs hτ hmρ
  have hmove := isComplexMoveOn_before (ρ := ρ) (m := m) hU ht (by linarith only [htρ.1, hρ]) hB hA hH hAs hs.2 hτ.2
    (by linarith only [hs.1, hτ.1]) (T := (S.cells (𝔖.D.toDomSeq.sc w) (𝔖.D.toDomSeq.sc_le w)).sites
      ((S.cells (𝔖.D.toDomSeq.sc w) (𝔖.D.toDomSeq.sc_le w)).cubeOf w)) (fun z hz ↦ hwY z (bc_eq_of_mem_sites hz).1)
    (𝔖.D.toDomSeq.sc_le w) (fun z hz ↦ by
      rw [← (bc_eq_of_mem_sites hz).2]; exact 𝔖.D.toDomSeq.mem_sc z) (fun z hz ↦ hHm z (bc_eq_of_mem_sites hz).1)
  exact h hSL h11 hmT 𝔖.D hRM hm (by linarith only [hmρ.1, hρ]) (CubeGrid.mem_sites.2 rfl) rfl hmove

end Factor

end CoreLean.WilsonLoop.LocalisedSetting

end

end
