module

public import CoreLean.CubicGradient
public import CoreLean.PhiBox
public import CoreLean.RetainedPairGeometry
public import CoreLean.StepCubePartition
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields

/-!
# The gradient of the potential of a triple in divergence form

The functions `T`, `𝖣` and `𝖭` of the triple of the operators with parameters (Core
`def:operator-triple`), at every `1`-form and not only at the forms supported in `Z(σ)`, and the two
entries `K`, `p` of the divergence form `𝖭(A') = D^*_𝐔 K + p` (Supplement
`eq:gradient-representation`).

## Main definitions

For the families `E`, a centre, parameters, and a quadruple `Φ = (𝐔, K, ψ, p)`:

* `ParameterFamilies.linearise`: the linearising map `𝖣`.
* `ParameterFamilies.lineariseCubic` is the cubic remainder `𝖣₃ = 𝖣 - 𝖢⁽²⁾`.
* `ParameterFamilies.unshift`: `T(A') = A' - H 𝖣(A')`.
* `ParameterFamilies.movedConfig`: `W = e^{iaT(A')} 𝐔`.
* `ParameterFamilies.gradientForm`, `ParameterFamilies.gradient`: the gradient `𝖭` of the potential,
  at all bonds and on `Z(σ)`.
* `ParameterFamilies.gradientCurl`, `ParameterFamilies.gradientValue`: the entries `K` and `p`, and
  `ParameterFamilies.gradientSource`: the source `(K, 0, p)`.
* `ParameterFamilies.IsGradientSourceAt`: `𝖭(A') = D^*_𝐔 K + p` at a bond.
* `ParameterFamilies.solutionAt`: `𝓗(s; 𝔟)` with another source term.
* `ParameterFamilies.cubeAction`: `f_□(s; 𝔟) = Φ_□(𝓗(s; 𝔟))`.

## Main statements

* `ParameterFamilies.linearise_eq_tripleDcan`: at a form supported in `Z(σ)`, `𝖣` is upstream's
  `tripleDcan`, with which `ParameterFamilies.solution` is formed.
* `ParameterFamilies.plaqIn_of_mem_enlargement`,
  `ParameterFamilies.isInteriorBond_of_mem_enlargement`: the plaquettes and the bonds near `Z(σ)`
  lie in `Y(σ)`, the bonds as interior bonds.

## Implementation notes

* The argument `A'` of Supplement `prop:two-run-gradients` is a form on the whole lattice, and so is
  the shifted argument `A''`, so the functions are needed at all forms.
* The maps read a form through its projection to `𝔤ᶜ`, so that their derivatives are those on the
  forms with values in `𝔤ᶜ`, and the transposes have values in `𝔤ᶜ`.
* `lineariseCubic` is reducible so that rewriting under `fderiv` also works with the explicit
  difference `𝖣 - 𝖢⁽²⁾`.
* **Interior bonds.**  `D^*_𝐔 K` at a bond is formed with the plaquettes which contain the bond, so
  the source gives it a meaning at the *interior* bonds of a set, those whose plaquettes lie in the
  set (Core `def:local-divergence-form`; upstream's `IsInteriorBond`).
* `𝔇(A')ᵀ μ₁` with `μ₁ = Hᵀ j` is `(H 𝔇(A'))ᵀ j`, a transpose for the pairing of the `1`-forms.

## References

* Core `def:operator-triple`, `def:potential`, `eq:potential-gradients`, `lem:cubic-gradient`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies PairConcrete ConcretePairing
  StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Form1 N (SequenceAverages.N0 T)

variable (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
  (A' : Form1 N (SequenceAverages.N0 T))

open Classical in
/-- **The linearising map `𝖣`** (Core `def:operator-triple`): the solution `ν` of
`ν = 𝖢(A' - Hν)` with values in `𝔤ᶜ` and `‖ν‖ ≤ a₃`, if there is one, at the projection of `A'` to
`𝔤ᶜ`. -/
def linearise : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat :=
  if h : ∃ ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat,
      (∀ c, ν c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃ ∧
      ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
        ((retainedLieProjection hG A').val - ((E.operators Yc σ s Φ).H ν).val)
    then h.choose else 0

open Classical in
/-- **At a form supported in `Z(σ)` the linearising map is that of the triple**, `tripleDcan`. -/
theorem linearise_eq_tripleDcan (A' : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    E.linearise Yc σ s Φ A'.val =
      tripleDcan hG (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) E.a₃ A' := by
  have hP : (retainedLieProjection hG A'.val).val = A'.val := by
    obtain ⟨X, hX⟩ := A'.2
    change SequenceOperators.piF1 hG Set.univ A'.val = A'.val
    rw [← hX]
    exact piF1_univ_piF1 hG _ X
  have key : ∀ p q : (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) → Prop, p = q →
      (if h : ∃ ν, p ν then h.choose else 0) = if h : ∃ ν, q ν then h.choose else 0 := by
    rintro p _ rfl
    rfl
  exact key _ _ (funext fun ν ↦ by rw [hP, Submodule.coe_sub])

/-- The linearising map of Core `def:operator-triple` reads the projection to `𝔤ᶜ`. -/
theorem linearise_lieProjection :
    E.linearise Yc σ s Φ (retainedLieProjection hG A').val = E.linearise Yc σ s Φ A' := by
  unfold linearise
  rw [retainedLieProjection_self]

/-- The cubic remainder `𝖣₃ = 𝖣 - 𝖢⁽²⁾` in Supplement `eq:gradient-representation`.
Both arguments of the quadratic term are projected to `𝔤ᶜ`. -/
@[reducible] def lineariseCubic : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat :=
  E.linearise Yc σ s Φ A' - retainedTripleSetQuadratic _ Φ.U
    (retainedLieProjection hG A').val (retainedLieProjection hG A').val

/-- The projected quadratic term subtracted in Supplement `eq:gradient-representation`. -/
@[simp]
theorem lineariseCubic_apply :
    E.lineariseCubic Yc σ s Φ A' = E.linearise Yc σ s Φ A' -
      retainedTripleSetQuadratic _ Φ.U (retainedLieProjection hG A').val
        (retainedLieProjection hG A').val := rfl

/-- The cubic remainder in Supplement `eq:gradient-representation` reads the projection to `𝔤ᶜ`. -/
theorem lineariseCubic_lieProjection :
    E.lineariseCubic Yc σ s Φ (retainedLieProjection hG A').val =
      E.lineariseCubic Yc σ s Φ A' := by
  rw [lineariseCubic_apply, lineariseCubic_apply, linearise_lieProjection,
    retainedLieProjection_self]

/-- **`T(A') = A' - H 𝖣(A')`** (Core `def:operator-triple`). -/
def unshift : Fine := A' - ((E.operators Yc σ s Φ).H (E.linearise Yc σ s Φ A')).val

/-- **`W = e^{iaT(A')} 𝐔`** (Supplement `prop:two-run-gradients`). -/
def movedConfig : Config N (SequenceAverages.N0 T) := expMul (aC T) (E.unshift Yc σ s Φ A') Φ.U

/-- The moved configuration in Supplement `prop:two-run-gradients` uses the unshifted field. -/
theorem movedConfig_def :
    E.movedConfig Yc σ s Φ A' = expMul (aC T) (E.unshift Yc σ s Φ A') Φ.U := rfl

/-- **The gradient `𝖭`** of the potential of the triple, at all bonds (Core
`def:operator-triple`). -/
def gradientForm : Fine :=
  retainedPotentialGradient hG
    (fun W ↦ retainedTripleSetPotential hG (ZSigma E.hD m n Yc σ) Φ.U Φ.J (E.operators Yc σ s Φ)
      (E.linearise Yc σ s Φ) W.val) (retainedLieProjection hG A')

/-- **The gradient `𝖭` on `Z(σ)`** (Core `def:operator-triple`). -/
def gradient : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  retainedTripleCompress hG _ (E.gradientForm Yc σ s Φ A')

/-- **The first entry** `K = F(W) - F(𝐔) - D_𝐔 A'` (Supplement `eq:gradient-representation`). -/
def gradientCurl : Form2 N (SequenceAverages.N0 T) :=
  curv (aC T) hG (E.movedConfig Yc σ s Φ A') - curv (aC T) hG Φ.U - D1 (aC T) Φ.U A'

/-- **The transpose** `(H d)ᵀ` of a linear map `d` into the data followed by `H(s)`. -/
def liftTranspose (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat)) :
    Fine →ₗ[ℂ] Fine :=
  transpose (pairForm1 (aC T)) (pairForm1 (aC T)) (pairForm1_nondegenerate (a0_pos T))
    (retainedTripleSetLift hG _ (E.operators Yc σ s Φ) ∘ₗ d.toLinearMap)

/-- The transpose in Core `eq:potential-gradients` moves the lifted derivative across
the trace pairing on ambient one-forms. -/
theorem liftTranspose_pair
    (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat))
    (B J : Fine) :
    pairForm1 (aC T) B (E.liftTranspose Yc σ s Φ d J) =
      pairForm1 (aC T) (retainedTripleSetLift hG _ (E.operators Yc σ s Φ) (d B)) J := by
  rw [pairForm1_symm, liftTranspose, transpose_spec, pairForm1_symm]
  rfl

/-- **The last entry** (Supplement `eq:gradient-representation`), with `A = T(A')`,
`p = (𝖤 D^*_W - D^*_𝐔)F(W) - Δ'(𝐔)A' - 𝔇(A')ᵀ μ₁ - 𝔇₃(A')ᵀ μ₂`.  The form `𝖤 D^*_W F(W)` is the
gradient of the action at `A` (`gradAction`), `μ₁ = Hᵀ(𝖭₀(A) + Δ(𝐔)A)` and `μ₂ = Hᵀ 𝐉`. -/
def gradientValue : Fine :=
  gradAction (aC T) hG Φ.U (E.unshift Yc σ s Φ A') -
    Ds2 (aC T) Φ.U (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) - hessOp' (aC T) hG Φ.U A' -
    E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) A')
      (N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') + hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A')) -
    E.liftTranspose Yc σ s Φ (fderiv ℂ (E.lineariseCubic Yc σ s Φ) A') Φ.J

/-- **The source** `(K, 0, p)` of the gradient (Supplement `eq:gradient-representation`). -/
def gradientSource : Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Fine :=
  (E.gradientCurl Yc σ s Φ A', 0, E.gradientValue Yc σ s Φ A')

/-- **The gradient is in divergence form at the bond `(x, x + a₀e_μ)`** (Supplement
`eq:gradient-representation`): `𝖭(A') = D^*_𝐔 K + p` there. -/
def IsGradientSourceAt (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : Prop :=
  E.gradientForm Yc σ s Φ A' μ x = retainedTripleSource Φ.U (E.gradientSource Yc σ s Φ A') μ x

/-- **The function `𝓗(s; 𝔟)` with the source term `𝔣`** in the place of `G̃(s)𝐉` (Core
`prop:parameter-field`(vii)). -/
def solutionAt (𝔟 : LBond T → Mat) (𝔣 : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) :=
  paramFieldSrc hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
    (extendParam σ fun c ↦ s c) Φ (rowsOf _ 𝔟) 𝔣

theorem solution_eq_solutionAt (𝔟 : LBond T → Mat) :
    E.solution Yc σ s Φ 𝔟 = E.solutionAt Yc σ s Φ 𝔟 (E.force Yc σ s Φ Φ.J) := rfl

/-- **The function `f_□(s; 𝔟) = Φ_□(𝓗(s; 𝔟))`** of the cube `k` of the step (proof of Core
`lem:remainder-local`), with the cube function `Φ_□` of the weight `ζ_□` of Core
`def:step-cubes`. -/
def cubeAction {q : ℕ} (k : Fin 4 → Fin q) (𝔟 : LBond T → Mat) : ℂ :=
  DirectAction.phiBox (fun x ↦ cubeZeta (ellT T.L T.mT) (piSide (S := T) m n) k (T.ef x)) Φ.U
    (a0 T) (E.solution Yc σ s Φ 𝔟).val

/-! ### The bonds near `Z(σ)` -/

omit [NeZero N] A' in
/-- A site within `a₀` of a site of `□̃^r` lies in `□̃^{r+1}`. -/
theorem _root_.CoreLean.WalkFamilies.mem_enl_of_dist_le {hM : 12 ≤ T.L ^ T.mM}
    {hR : 12 * T.L ≤ T.R} {q : Cube T hM hR} {r : ℕ} {y z : Site (SequenceAverages.N0 T)}
    (hz : z ∈ enl q r) (h : dist (T.ef y) (T.ef z) ≤ a0 T) : y ∈ enl q (r + 1) := by
  have hz' : dist (T.ef z) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM T q.1 := hz
  change dist (T.ef y) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM T q.1
  have h₁ : a0 T ≤ sp T.L T.k q.1 := by simpa [sp, a0] using T.sp_mono (Nat.zero_le (q.1 : ℕ))
  have h₂ : sp T.L T.k q.1 ≤ sM T q.1 :=
    le_mul_of_one_le_left (Lattices.sp_pos (k := T.k) T.Lpos _).le
      (by exact_mod_cast Nat.one_le_pow _ _ T.Lpos)
  have := dist_triangle (T.ef y) (T.ef z) (cubeC hM hR (q := q))
  push_cast
  linarith

variable {E Yc σ}

omit A' in
/-- The plaquettes which begin within `a₀` of a site of the enlargement of `Z(σ)` lie in `Y(σ)`: the
enlargement lies in the cubes `□̃⁵` with `□̃⁹ ⊆ Y(σ)`. -/
theorem plaqIn_of_dist_enlargement (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    {x y : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ))
    (hy : dist (T.ef y) (T.ef x) ≤ a0 T) (μ ν : Fin 4) :
    LatticePaths.PlaqIn (T.ef ⁻¹' region T m n Yc σ) μ ν y := by
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    have h : 12 * T.L ^ 2 ≤ T.L ^ T.mM :=
      calc 12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
        _ = T.L ^ 3 := by ring
        _ ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos h₃
    exact_mod_cast h
  obtain ⟨q, -, hq, h₅⟩ := enlargement_cube E.hD E.hR h12 hx
  have hY (r : ℕ) (hr : r ≤ 9) {z : Site (SequenceAverages.N0 T)} (hz : z ∈ enl q r) :
      z ∈ T.ef ⁻¹' region T m n Yc σ := hq (enl_mono q hr hz)
  have h₆ : y ∈ enl q 6 := mem_enl_of_dist_le h₅ hy
  exact ⟨hY 6 (by omega) h₆, hY 7 (by omega) (enl_add_unit h₆ μ),
    hY 7 (by omega) (enl_add_unit h₆ ν), hY 8 (by omega) (enl_add_unit (enl_add_unit h₆ μ) ν)⟩

omit A' in
/-- The plaquettes which begin in the enlargement of `Z(σ)` lie in `Y(σ)`. -/
theorem plaqIn_of_mem_enlargement (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) (μ ν : Fin 4) :
    LatticePaths.PlaqIn (T.ef ⁻¹' region T m n Yc σ) μ ν x :=
  plaqIn_of_dist_enlargement h₃ hL hx (by rw [dist_self]; exact (a0_pos T).le) μ ν

omit A' in
/-- **The bonds of the enlargement of `Z(σ)` are interior bonds of `Y(σ)`.** -/
theorem isInteriorBond_of_mem_enlargement (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L)
    {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ)) (μ : Fin 4) :
    RetainedSmallField.IsInteriorBond T (T.ef ⁻¹' region T m n Yc σ) μ x := by
  have h (ν : Fin 4) := plaqIn_of_mem_enlargement h₃ hL hx μ ν
  refine ⟨⟨(h μ).1, (h μ).2.1⟩, fun ν _ ↦ ⟨h ν, plaqIn_of_dist_enlargement h₃ hL hx ?_ μ ν⟩⟩
  have h' := dist_ef_add_unit (S := T) (x - unit _ ν) ν
  rwa [sub_add_cancel, dist_comm] at h'

end CoreLean.WilsonLoop.ParameterFamilies
