module

public import CoreLean.WilsonLoop.Core.CellCrossTerms

/-!
# The simultaneous chart of three directions in a cell

Core `lem:cell-smooth`, "The third order". Bound the seven numbers of a pair
direction by a common size. Three such directions, each normalised to one
third of the available radius, give a linear chart on the unit polydisc.

## Main definitions

`CellSize` controls a direction and its second entry. `IsCellRadius` specifies a radius
on which the chart takes values in the pair space.

## Main statements

`CellSize.exists_chart` constructs the simultaneous chart.
`exists_isCellRadius` supplies a uniform radius.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}
    {Q : Finset (Site S.size)} {j : ℕ} {β r s : ℝ}

/-- Size of a free pair direction in Core `lem:cell-smooth`. The first component
of the direction is the exponent in units of the fine spacing times the field.
All seven tests are local to the domain. -/
def CellSize (S : Scales) (Q : Finset (Site S.size)) (j : ℕ) (β r : ℝ)
    (V : CellPairIdx S.size → G.lieCSubmodule hG) : Prop :=
  (∃ A : Form1 N S.size, (∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC) ∧
    (∀ b ∈ bondsIn Q, (V (.inl b)).val = (S.spacing 0 : ℂ) • A b.1 b.2) ∧
    IsFieldOfSize S 1 Q j r A) ∧
  HasDivergenceSize G S 1 Q j β r (fun b ↦ (V (.inr b.val)).val)

namespace CellSize

variable {U V : CellPairIdx S.size → G.lieCSubmodule hG}

/-- A larger radius preserves the size bound in Core `lem:cell-smooth`. -/
theorem mono (h : CellSize S Q j β r V) (hrs : r ≤ s) : CellSize S Q j β s V := by
  obtain ⟨⟨A, hm, he, ha⟩, hd⟩ := h
  exact ⟨⟨A, hm, he, ha.mono_const hrs⟩, hd.mono_const hrs⟩

/-- Bounds on two chart directions add in Core `lem:cell-smooth`. -/
theorem add (hu : CellSize S Q j β r U) (hv : CellSize S Q j β s V) :
    CellSize S Q j β (r + s) (U + V) := by
  obtain ⟨⟨A, hm, he, ha⟩, hd⟩ := hu
  obtain ⟨⟨B, hn, hf, hb⟩, hj⟩ := hv
  refine ⟨⟨A + B, fun b h ↦ (G.lieCSubmodule hG).add_mem (hm b h) (hn b h),
    ?_, ha.add hb⟩, hd.add hG hj⟩
  intro b h
  simp only [Pi.add_apply, Submodule.coe_add, he b h, hf b h, smul_add]

/-- Scaling a chart direction scales its bound by the modulus (Core `lem:cell-smooth`). -/
theorem smul (h : CellSize S Q j β r V) (z : ℂ) :
    CellSize S Q j β (‖z‖ * r) (z • V) := by
  obtain ⟨⟨A, hm, he, ha⟩, F, hf, hs⟩ := h
  have mul {a : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} (h : a * ‖M‖ ≤ r) :
      a * ‖z • M‖ ≤ ‖z‖ * r := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  refine ⟨⟨z • A, fun b h ↦ (G.lieCSubmodule hG).smul_mem z (hm b h), ?_,
    fun b h ↦ mul (ha.A_le b h), ?_⟩, z • F, hf.smul hG z, ?_⟩
  · intro b h
    change z • (V (.inl b)).val = _ • z • A b.1 b.2
    rw [he b h, smul_comm]
  · intro x μ ν hx
    rw [Pi.smul_apply, ← DfwLinearMap_apply, map_smul, Pi.smul_apply]
    exact mul (ha.grad_le x μ ν hx)
  · refine ⟨fun x hx μ ν hy ↦ mul (hs.K_le x hx μ ν hy), ?_,
      fun x hx hy ↦ mul (hs.ψ_le x hx hy), ?_, fun b hb ht ↦ mul (hs.p_le b hb ht)⟩
    · rw [mul_div_assoc]
      exact hs.K_holder.smul z
    · rw [mul_div_assoc]
      exact hs.ψ_holder.smul z

private theorem disc (h : CellSize S Q j β r V) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    CellSize S Q j β δ ((w / (↑(r / δ) : ℂ)) • V) := by
  refine (h.smul _).mono ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ r / δ)) hr.le).trans_eq (by field_simp)

/-- The polydisc for the transformed pair, affine direction and remainder in
`lem:cell-smooth`. Only the first direction must be in the half polydisc. -/
theorem exists_chart {W : CellPairIdx S.size → G.lieCSubmodule hG}
    (hu : CellSize S Q j β r U) (hv : CellSize S Q j β r V) (hw : CellSize S Q j β s W)
    (hr : 0 < r) (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : (ℂ × ℂ × ℂ) →L[ℂ] (CellPairIdx S.size → G.lieCSubmodule hG))
      (p a b : ℂ × ℂ × ℂ), (∀ v ∈ ball 0 1, CellSize S Q j β (3 * δ) (T v)) ∧
        T p = U ∧ T a = V ∧ T b = W ∧ ‖p‖ = r / δ ∧ ‖a‖ = r / δ ∧ ‖b‖ = s / δ := by
  let T : (ℂ × ℂ × ℂ) →ₗ[ℂ] (CellPairIdx S.size → G.lieCSubmodule hG) :=
    { toFun := fun v ↦ (v.1 / (↑(r / δ) : ℂ)) • U + (v.2.1 / (↑(r / δ) : ℂ)) • V +
        (v.2.2 / (↑(s / δ) : ℂ)) • W
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_div, add_smul]; abel
      map_smul' := by intros; simp [mul_div_assoc, smul_add, mul_smul] }
  refine ⟨T.toContinuousLinearMap, (↑(r / δ), 0, 0), (0, ↑(r / δ), 0),
    (0, 0, ↑(s / δ)), ?_, ?_⟩
  · intro v hball
    have hv' := (mem_ball_zero_iff.mp hball).le
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hv'
    exact (((hu.disc hr hδ hv'.1).add (hv.disc hr hδ hv'.2.1)).add
      (hw.disc hs hδ hv'.2.2)).mono (by linarith)
  · have hr' : (↑(r / δ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : r / δ ≠ 0)
    have hs' : (↑(s / δ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : s / δ ≠ 0)
    simp only [Complex.ofReal_div] at hr' hs'
    simp [T, hr', hs', Prod.norm_def, abs_of_pos hr, abs_of_pos hs, abs_of_pos hδ,
      max_eq_right (div_pos hs hδ).le, (div_pos hr hδ).le]

end CellSize

/-- The radius for the three directions of `lem:cell-smooth`, each allocated
a third of the radius from the near-pair theorem. -/
def IsCellRadius [NeZero N] {C : CubeSystem} (P : PairSpaceParams N C G) (j : ℕ)
    (α₀ α₁ δ : ℝ) : Prop :=
  ∀ {X : Finset (Site C.size)} {V : CellPairIdx C.size → G.lieCSubmodule P.setting.hG},
    CellSize C.toScales X j P.βd (3 * δ) V →
      pairExp P.setting.hG X V ∈ pairSpace P j X α₀ α₁ α₀

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Core `lem:cell-smooth`. The chart radius is uniform in the scale and torus. -/
theorem exists_isCellRadius {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ δ > (0 : ℝ), ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ C.k → IsCellRadius P j α₀ α₁ δ := by
  obtain ⟨ρ, hρ, hm⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  refine ⟨ρ / 3, by positivity, ?_⟩
  rintro C P e hP k hk X V ⟨⟨A, ha, he, hs⟩, hJ⟩
  rw [show 3 * (ρ / 3) = ρ by ring] at hs hJ
  refine hm P e hP hk ha ?_ hs (fun b ↦ (V (.inr b.val)).property) hJ
  intro b
  simp only [pairExp, he b.val b.property, smul_smul]

/-- Core `lem:cell-smooth`, "The quadratic part". Apply the Ward and Taylor
estimates on the simultaneous chart at the three prescribed directions. -/
theorem RegularFamily.IsRegular.norm_pairTerm_sub_le_of_cellSize
    {C : CubeSystem} {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}
    {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ δ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    (hδ : 0 < δ) (hm : IsCellRadius P j α₀ α₁ δ)
    {U V W : CellPairIdx C.size → G.lieCSubmodule P.setting.hG}
    {l : Site C.size → G.lieCSubmodule P.setting.hG} (he : U = pairGradient l + (V + W))
    (hu : CellSize C.toScales ((C.pi j hj).unionSites X) j P.βd r U)
    (hv : CellSize C.toScales ((C.pi j hj).unionSites X) j P.βd r V)
    (hw : CellSize C.toScales ((C.pi j hj).unionSites X) j P.βd s W)
    (hr : 0 < r) (hs : 0 < s) (hp : r / δ ≤ 1 / 2) :
    ‖E.pairTerm P.setting.hG X z U - E.pairTerm P.setting.hG X z 0 -
      (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (E.pairTerm P.setting.hG X z)) 0 V V‖ ≤
      2 * (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) * (r / δ) ^ 3 +
      2 * (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) *
        (2 * (r / δ) * (s / δ) + (s / δ) ^ 2) := by
  obtain ⟨T, p, a, b, hT, hu', hv', hw', hp', ha, hb⟩ :=
    hu.exists_chart hv hw hr hs hδ
  have h := hE.norm_pairTerm_sub_affine_le hsimple hL hP₀ hP hα₀ hα₁ hX hz T
    (fun v hv ↦ hm (hT v hv)) (hp'.trans_le hp) a b (l := l)
    (by rw [hu', map_add, hv', hw', he])
  rwa [hu', hv', hp', ha, hb] at h

end CoreLean.WilsonLoop
