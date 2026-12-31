module

public import CoreLean.HolderTelescope
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Core.HessianPlaquetteVertex
public import CoreLean.WilsonLoop.Core.PlaquetteBonds
public import CoreLean.WilsonLoop.Lattice.TraceRepresentative

/-!
# The commutator term in the defect of the one-form operator

The polarised Hessian of Core `eq:hessian-form` splits into a real plaquette summand and the
commutator summand `hessBilCommPart` (`hessBil_eq_realPart_add`). The real summand on two lattices
is `CurvatureDefectReal.lean`. This file writes the defect of the commutator summand,

`δ_c(T, B) = β_c^{(aL)}(Q(V)T, Q(V)B; V') - β_c^{(a)}(T, B; V)`,

as the pairing of the gradient of the test field `T` with a source `s'₁` plus the pairing of `T`
with a source `s'₀` (Supplement, `lem:curvature-term`, "The commutator terms").

## Main definitions

* `hessBilCommPartL`: the commutator summand as a linear functional (the covariant gradient as a
  linear map is `WilsonLoop.gradULinearMap`).
* `bondGrad`, `pathKernel`: the signed differences along a bond, read from a gradient field,
  and their transported sum along a path; at the gradient of a form each step is the bond
  difference (`bondGrad_gradU`), so the sum telescopes up to the axial transport error of each
  step.
* `MultiscaleAverages.readerOffset`, `lineOffset`, `readerPath`: the geometry of a reader, the
  axial path from a bond of the fine plaquette to a bond of a line of the coarse bond.
* `MultiscaleAverages.valDiff`: the differences `Δ_T` between the bond values of a coarse
  plaquette under `Q(V)T` and those of a fine plaquette which it reads, transported.
* `MultiscaleAverages.valKernel`: their first-order part, the differences of `T` along the axial
  paths from the bond of the fine plaquette to the bonds of the lines of the coarse bond.
* `MultiscaleAverages.commGradFun`, `commSource1On`, `commSource0On`: the sources, as
  representatives (`pairRep`) of explicit linear functionals.

## Main statements

* `hessBil_commPart_defect_on_eq`: the exact identity for every test in the enlarged cube.
* `hessBilCommPart_eq_sum_readers`: the fine summand grouped by the readers of
  `eq:two-form-average`.
* `commRestFun_apply`: the explicit form of the functional of `s'₀`, the three remainders of the
  Supplement's proof.

The bound of the sources is `exists_commSourceOn_shell_bound` (`CurvatureCommBound.lean`).

## Implementation notes

The sources are the representatives of linear functionals: `s'₁` represents the functional
`G ↦ ψ_B(G)` in which the gradient `G = ∇_V T` enters through `valKernel`, and `s'₀` represents
`T ↦ δ_c(T, B) - ψ_B(∇_V T)`. So the identity is exact by construction and the content is in the
bounds, which reduce to the values of the functionals on the forms carried by one bond
(`norm_pairRep_le`). The commutator summand is kept with `Im U(∂p)`, unprojected, so no
Lie-algebra hypothesis on `T` or `B` enters. The functional `ψ_B` reads only the coarse plaquettes
whose boxes lie in the enlarged cube, so that no smallness is assumed outside it.

## References

Core `eq:hessian-form`, `def:current`. Supplement `def:two-local-sequences`,
`eq:two-form-average`, `lem:divergence-relations`, `lem:average-curvature`, `lem:curvature-term`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths RegularAverages BlockHolonomies Transports WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ## The commutator summand on one lattice

The rules for `commPBil` below are the algebra of the defect calculation: the defect of
`C[·, ·]` between the coarse and the fine plaquette splits into a difference of the first
arguments, minus its first-order part, and a difference of the second arguments
(`ntr_commPBil_defect`, `ntr_commPBil_sub`). -/

theorem commPBil_add_left (P P' Q : Fin 4 → Mat) :
    commPBil (P + P') Q = commPBil P Q + commPBil P' Q := by
  rw [commPBil_comm, commPBil_add_right, commPBil_comm Q, commPBil_comm Q]

theorem commPBil_smul_left (c : ℂ) (P Q : Fin 4 → Mat) :
    commPBil (c • P) Q = c • commPBil P Q := by
  rw [commPBil_comm, commPBil_smul_right, commPBil_comm]

theorem commPBil_sub_left (P P' Q : Fin 4 → Mat) :
    commPBil (P - P') Q = commPBil P Q - commPBil P' Q := by
  rw [eq_sub_iff_add_eq, ← commPBil_add_left, sub_add_cancel]

theorem commPBil_sub_right (P Q Q' : Fin 4 → Mat) :
    commPBil P (Q - Q') = commPBil P Q - commPBil P Q' := by
  rw [eq_sub_iff_add_eq, ← commPBil_add_right, sub_add_cancel]

@[simp] theorem commPBil_zero_left (Q : Fin 4 → Mat) : commPBil 0 Q = 0 := by
  simpa using commPBil_smul_left 0 0 Q

/-- The bilinear algebra of Supplement `lem:curvature-term` with a correction `K` of the first
argument: `C[P, Q] - C[P₀, Q₀] - C[K, Q]` is
`C[P - P₀ - K, Q] + C[P₀, Q - Q₀]`, paired with a matrix `W`. -/
theorem ntr_commPBil_defect (P Q P₀ Q₀ K : Fin 4 → Mat) (W : Mat) :
    ntr (commPBil P Q * W) - ntr (commPBil P₀ Q₀ * W) - ntr (commPBil K Q * W) =
      ntr ((commPBil (P - P₀ - K) Q + commPBil P₀ (Q - Q₀)) * W) := by
  simp only [commPBil_sub_left, commPBil_sub_right, add_mul, sub_mul, ntr_add', ntr_sub]
  ring

/-- The bilinear algebra of Supplement `lem:curvature-term`: `C[P, Q] - C[P₀, Q₀]` is
`C[P - P₀, Q] + C[P₀, Q - Q₀]`, paired with a matrix `W`. -/
theorem ntr_commPBil_sub (P Q P₀ Q₀ : Fin 4 → Mat) (W : Mat) :
    ntr (commPBil P Q * W) - ntr (commPBil P₀ Q₀ * W) =
      ntr ((commPBil (P - P₀) Q + commPBil P₀ (Q - Q₀)) * W) := by
  simpa [ntr] using ntr_commPBil_defect P Q P₀ Q₀ 0 W

/-- The commutator summand of the polarised Hessian, as a linear functional of its first
argument. -/
def hessBilCommPartL (a : ℂ) (U : Config N n) (A : Form1 N n) : Module.Dual ℂ (Form1 N n) where
  toFun F := hessBilCommPart a U F A
  map_add' F F' := by
    simp only [hessBilCommPart, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · rw [show pexp (F + F') U μ ν x = pexp F U μ ν x + pexp F' U μ ν x from
        funext (pexp_add U F F' μ ν x), commPBil_add_left, add_mul, ntr_add', mul_add]
    · rw [add_zero]
  map_smul' c F := by
    simp only [hessBilCommPart, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · rw [show pexp (c • F) U μ ν x = c • pexp F U μ ν x from funext (pexp_smul U c F μ ν x),
        commPBil_smul_left, Matrix.smul_mul, ntr_smul]
      ring
    · rw [mul_zero]

@[simp] theorem hessBilCommPartL_apply (a : ℂ) (U : Config N n) (F A : Form1 N n) :
    hessBilCommPartL a U A F = hessBilCommPart a U F A := rfl

/-! ## Differences along paths, read from a gradient field -/

/-- **The signed difference along a bond**, read from a field `G` in the place of the gradient
`∇_U T` and for the component `κ`: `a G_{ρκ}(x)` on the positive bond `(x, x + e_ρ)`, and
`-a Ad_{U(b)} G_{ρκ}(x - e_ρ)` on the negative bond `b = (x, x - e_ρ)`. At `G = ∇_U T` it is
the difference `Ad_{U(b)} T_κ(b₊) - T_κ(b₋)` (`bondGrad_gradU`). -/
def bondGrad (a : ℂ) (U : Config N n) (G : Fin 4 × Fin 4 → Form0 N n) (κ : Fin 4)
    (b : Bond n) : Mat :=
  if b.pos then a • G (b.dir, κ) b.site else -(a • Ad (U.val b) (G (b.dir, κ) b.plus))

omit [NeZero n] in
/-- `bondGrad` at the gradient of a form is the bond difference. -/
theorem bondGrad_gradU {a : ℂ} (ha : a ≠ 0) (U : Config N n) (T : Form1 N n) (κ : Fin 4)
    (b : Bond n) : bondGrad a U (gradU a U T) κ b = bondDiff U (T κ) b := by
  obtain ⟨x, ρ, s⟩ := b
  cases s
  · change -(a • Ad (U ρ (x - unit n ρ))⁻¹ (a⁻¹ • (Ad (U ρ (x - unit n ρ))
        (T κ (x - unit n ρ + unit n ρ)) - T κ (x - unit n ρ)))) =
      Ad (U ρ (x - unit n ρ))⁻¹ (T κ (x - unit n ρ)) - T κ x
    rw [sub_add_cancel, Ad_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, Ad_sub, Ad_inv_Ad]
    abel
  · simp [bondGrad, gradU, Dfw, Bond.plus, Config.val, smul_smul, mul_inv_cancel₀ ha, bondDiff]

omit [NeZero n] in
theorem bondGrad_add (a : ℂ) (U : Config N n) (G G' : Fin 4 × Fin 4 → Form0 N n) (κ : Fin 4)
    (b : Bond n) : bondGrad a U (G + G') κ b = bondGrad a U G κ b + bondGrad a U G' κ b := by
  unfold bondGrad
  split_ifs <;> simp only [Pi.add_apply, smul_add, Ad_add, neg_add]

omit [NeZero n] in
theorem bondGrad_smul (a c : ℂ) (U : Config N n) (G : Fin 4 × Fin 4 → Form0 N n) (κ : Fin 4)
    (b : Bond n) : bondGrad a U (c • G) κ b = c • bondGrad a U G κ b := by
  unfold bondGrad
  split_ifs <;> simp only [Pi.smul_apply, Ad_smul, smul_comm a c, smul_neg]

/-- **The transported differences along a path**: `Σ_{b ∈ γ} Ad_{u(b₋)} bondGrad G κ b`, the
signed steps read from the field `G` (`bondGrad`) and transported to the gauge `u`, a linear map
of `G`. In a gauge `u` in which the transports of `U` along `γ` are those of
`u`, at `G = ∇_U T` it telescopes to `Ad_{u(γ₊)} T_κ(γ₊) - Ad_{u(γ₋)} T_κ(γ₋)`; in general it
telescopes up to the transport error of each step (`norm_pathKernel_sub_le`). -/
def pathKernel (a : ℂ) (U : Config N n) (u : Site n → GLN) (κ : Fin 4) (γ : List (Bond n)) :
    (Fin 4 × Fin 4 → Form0 N n) →ₗ[ℂ] Mat where
  toFun G := (γ.map fun b ↦ Ad (u b.site) (bondGrad a U G κ b)).sum
  map_add' G G' := by simp only [bondGrad_add, Ad_add, List.sum_map_add]
  map_smul' c G := by simp only [bondGrad_smul, Ad_smul, list_sum_map_smul, RingHom.id_apply]

/-! ## Two lattices -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- The first corner `x + s e_μ + t e_ν` of a plaquette of the square `□_x` of the coarse
plaquette `p_{μν}(y)` (Supplement, `eq:two-form-average`), with `x` the point `w` of the block. -/
def readerSite (y : Site (nn h m k (j + 1))) (μ ν : Fin 4) (w : Pts h) (s t : ℕ) :
    Site (nn h m k j) :=
  ofs (up h m k j y) (offP h w) + s • unit _ μ + t • unit _ ν

/-- The offset of the first corner of the bond `i` of the reader plaquette of `□_w` with the
shifts `s, t`, from the centre of the block of the coarse plaquette. -/
def readerOffset (w : Pts h) (μ ν i : Fin 4) (s t : ℕ) : Fin 4 → ℤ :=
  offP h w + Pi.single μ (s : ℤ) + Pi.single ν (t : ℤ) + plaqOffset μ ν i

/-- The offset of the bond `r` of the line from the block point `x` along the coarse bond `i` of
the plaquette, from the centre of the block of the coarse plaquette. -/
def lineOffset (x : Pts h) (μ ν i : Fin 4) (r : ℕ) : Fin 4 → ℤ :=
  offP h x + (2 * h + 1 : ℤ) • plaqOffset μ ν i + Pi.single (plaqDir μ ν i) (r : ℤ)

/-- **The path of a reader**: the axial path, through the coordinates `0, 1, 2, 3` in this
order, from the bond `i` of the reader plaquette to the bond `r` of the line from `x`. -/
def readerPath {n : ℕ} (y : Site n) (μ ν i : Fin 4) (w : Pts h) (s t : ℕ) (x : Pts h)
    (r : ℕ) : List (Bond n) :=
  stair y (lineOffset x μ ν i r - readerOffset w μ ν i s t) [0, 1, 2, 3]
    (readerOffset w μ ν i s t)

/-- **The value differences** `Δ_T` of Supplement `lem:curvature-term`: the bond values of the
coarse plaquette `p_{μν}(y)` under `Q(V)T` minus those of the fine plaquette `p_{μν}(z)`,
transported to the centre of the block of `y` along the axial path. -/
def valDiff (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (T : Form1 N (nn h m k j)) (μ ν : Fin 4) (y : Site (nn h m k (j + 1)))
    (z : Site (nn h m k j)) : Fin 4 → Mat :=
  pexp (Qstep h m k j V T) V' μ ν y - fun i ↦ Ad (uG V (up h m k j y) h z) (pexp T V μ ν z i)

/-- **The first-order part of `Δ_T`** (Supplement, `lem:divergence-relations` in the form of its
second part). For the bond `i` of the plaquette of `□_w` with the shifts `s, t`, the mean over the
`L⁵` bonds `b'` of the lines of the coarse bond `i` of `p_{μν}(y)` of the differences of `T` along
the axial path from the fine bond to `b'`, read from the gradient field `G = ∇_V T` and
transported to the centre of the block of `y`. -/
def valKernel (a : ℂ) (V : Config N (nn h m k j)) (y : Site (nn h m k (j + 1))) (μ ν : Fin 4)
    (w : Pts h) (s t : ℕ) :
    (Fin 4 × Fin 4 → Form0 N (nn h m k j)) →ₗ[ℂ] Fin 4 → Mat :=
  LinearMap.pi fun i ↦ ((plaqOrientation i : ℂ) * ((((2 * h + 1) ^ 5 : ℕ) : ℂ))⁻¹) •
    ∑ w' : Pts h, ∑ r ∈ range (2 * h + 1),
      pathKernel a V (uG V (up h m k j y) h) (plaqDir μ ν i)
        (readerPath (up h m k j y) μ ν i w s t w' r)

/-- The defining identity of `valKernel`, at the bond `i`. -/
theorem valKernel_apply (a : ℂ) (V : Config N (nn h m k j)) (y : Site (nn h m k (j + 1)))
    (μ ν : Fin 4) (w : Pts h) (s t : ℕ) (G : Fin 4 × Fin 4 → Form0 N (nn h m k j)) (i : Fin 4) :
    valKernel a V y μ ν w s t G i =
      (plaqOrientation i : ℂ) • ((((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ •
        ∑ x : Pts h, ∑ r ∈ range (2 * h + 1),
          pathKernel a V (uG V (up h m k j y) h) (plaqDir μ ν i)
            (readerPath (up h m k j y) μ ν i w s t x r) G) := by
  simp only [valKernel, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, mul_smul]

/-- The linear functional `P ↦ tr(C[P, P'] W)` of the first argument of `commPBil`. -/
def commTraceL (P' : Fin 4 → Mat) (W : Mat) : (Fin 4 → Mat) →ₗ[ℂ] ℂ where
  toFun P := ntr (commPBil P P' * W)
  map_add' P P' := by rw [commPBil_add_left, add_mul, ntr_add']
  map_smul' c P := by rw [commPBil_smul_left, Matrix.smul_mul, ntr_smul, RingHom.id_apply,
    smul_eq_mul]

@[simp] theorem commTraceL_apply (P' : Fin 4 → Mat) (W : Mat) (P : Fin 4 → Mat) :
    commTraceL P' W P = ntr (commPBil P P' * W) := rfl

open scoped Classical in
/-- **The functional of the gradient** whose representative is the source `s'₁` of Supplement
`lem:curvature-term`: the part of the commutator defect in which the value differences of the
test are replaced by their first-order part `valKernel`, summed over the coarse plaquettes whose
boxes lie in `Ω`. -/
def commGradFun (a : ℂ) (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j))) :
    Module.Dual ℂ (Fin 4 × Fin 4 → Form0 N (nn h m k j)) :=
  ∑ y, ∑ μ, ∑ ν, if μ < ν ∧ boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Ω then
    (Complex.I * (a * (2 * h + 1 : ℕ)) ^ 2 * (Fintype.card (Pts h) : ℂ)⁻¹) •
      ∑ w : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
        commTraceL (pexp (Qstep h m k j V B) V' μ ν y)
            (Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
              (imW (plaq V μ ν (readerSite y μ ν w s t)))) ∘ₗ
          valKernel a V y μ ν w s t
    else 0

/-- **The remainder functional** whose representative is the source `s'₀`: the commutator
defect minus the gradient part `commGradFun`. -/
def commRestFun (a : ℂ) (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j))) :
    Module.Dual ℂ (Form1 N (nn h m k j)) :=
  hessBilCommPartL (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B) ∘ₗ Qstep h m k j V -
    hessBilCommPartL a V B - commGradFun a V V' B Ω ∘ₗ gradULinearMap a V

/-- **The source `s'₁`** of the commutator term in Supplement `lem:curvature-term`, paired with the
gradient `(∇_V T)_{μν}`. It vanishes away from the boxes in `Ω`. -/
def commSource1On (a : ℂ) (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j))) : Form2 N (nn h m k j) :=
  fun μ ν ↦ pairRep a (commGradFun a V V' B Ω) (μ, ν)

open scoped Classical in
/-- **The source `s'₀`** of the commutator term in Supplement `lem:curvature-term`, restricted as
`realSource0On` to the bonds which a test in `Ω` may carry. -/
def commSource0On (a : ℂ) (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j))) : Form1 N (nn h m k j) :=
  fun μ s ↦ if PlaqBoxesIn h m k j Ω (fun R ↦ s ∈ R ∧ s + unit _ μ ∈ R) then
    pairRep a (commRestFun a V V' B Ω) μ s else 0

/-- Evaluate the remainder in Supplement `lem:curvature-term` before grouping the readers. -/
theorem commRestFun_eq_sub (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j)))
    (T : Form1 N (nn h m k j)) :
    commRestFun a V V' B Ω T =
      hessBilCommPart (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V T) (Qstep h m k j V B) -
        hessBilCommPart a V T B - commGradFun a V V' B Ω (gradU a V T) := by
  simp only [commRestFun, LinearMap.sub_apply, LinearMap.comp_apply, hessBilCommPartL_apply,
    gradULinearMap_apply]

/-- The gradient source of Supplement `lem:curvature-term` evaluated at a pair of directions. -/
theorem commSource1On_apply (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j)))
    (μ ν : Fin 4) :
    commSource1On a V V' B Ω μ ν = pairRep a (commGradFun a V V' B Ω) (μ, ν) := rfl

/-- **Supplement `lem:curvature-term`, the commutator summand.** For every test `T` carried by
the bonds whose boxes lie in the enlarged cube `Ω`, the defect of the commutator summand is the
pairing of `∇_V T` with `s'₁` plus the pairing of `T` with `s'₀`. The input `B` is arbitrary. -/
theorem hessBil_commPart_defect_on_eq {a : ℂ} (ha : a ≠ 0) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) (T : Form1 N (nn h m k j))
    (hT : ∀ μ s, T μ s ≠ 0 → PlaqBoxesIn h m k j Ω (fun R ↦ s ∈ R ∧ s + unit _ μ ∈ R)) :
    hessBilCommPart (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V T) (Qstep h m k j V B) -
      hessBilCommPart a V T B =
    (∑ μ, ∑ ν, pair0 a (gradU a V T (μ, ν)) (commSource1On a V V' B Ω μ ν)) +
      pair1 a T (commSource0On a V V' B Ω) := by
  have h₁ : ∑ μ, ∑ ν, pair0 a (gradU a V T (μ, ν)) (commSource1On a V V' B Ω μ ν) =
      commGradFun a V V' B Ω (gradULinearMap a V T) := by
    rw [gradULinearMap_apply, ← sum_pair0_pairRep ha _ (gradU a V T), Fintype.sum_prod_type]
    simp only [commSource1On_apply]
  have h₀ : pair1 a T (commSource0On a V V' B Ω) = commRestFun a V V' B Ω T := by
    rw [← pair1_pairRep ha (commRestFun a V V' B Ω) T]
    unfold pair1 pair0
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun s _ ↦ ?_
    by_cases hs : T μ s = 0
    · simp [hs, ntr]
    · simp only [commSource0On, ite_eq_left (hT μ s hs)]
  rw [h₁, h₀, commRestFun_eq_sub, gradULinearMap_apply, add_sub_cancel]

/-- **The fine commutator summand, grouped by the readers** (Supplement, the proof of
`lem:curvature-term`): each fine plaquette is read by `L²` pairs of a coarse plaquette and a point
of its block, and the summand of a plaquette is invariant under the transports. -/
theorem hessBilCommPart_eq_sum_readers (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (T B : Form1 N (nn h m k j)) :
    hessBilCommPart a V T B = ∑ y, ∑ μ, ∑ ν, if μ < ν then
      Complex.I * (a * (2 * h + 1 : ℕ)) ^ 2 * (Fintype.card (Pts h) : ℂ)⁻¹ *
        ∑ w : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
          ntr (commPBil
              (fun i ↦ Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
                (pexp T V μ ν (readerSite y μ ν w s t) i))
              (fun i ↦ Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
                (pexp B V μ ν (readerSite y μ ν w s t) i)) *
            Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
              (imW (plaq V μ ν (readerSite y μ ν w s t))))
      else 0 := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : (Fintype.card (Pts h) : ℂ) = ((2 * h + 1 : ℕ) : ℂ) ^ 4 := by simp [Pts]
  rw [hessBilCommPart, sum_comm, sum_comm (s := univ (α := Site (nn h m k (j + 1))))]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm, sum_comm (s := univ (α := Site (nn h m k (j + 1))))]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [SFCov.commPBil_Ad, SFCov.ntr_Ad_Ad, ← mul_sum]
    have e := sum_readers_translate hj μ ν fun z ↦
      ntr (commPBil (pexp T V μ ν z) (pexp B V μ ν z) * imW (plaq V μ ν z))
    simp only [readerSite]
    rw [e, hc, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  · simp

/-- **The explicit form of the remainder functional** (Supplement, the proof of
`lem:curvature-term`, "The commutator terms"). On every test `T`, `commRestFun` is the sum over the
coarse plaquettes of the curvature remainder `Im V'(∂p') - L⁻⁴ Σ_{(x, p)} Ad Im V(∂p)`
(`lem:average-curvature`; unprojected, and dimensionless: the curvatures times the squared spacings,
the mean `meanTransport` over the `L⁴` points of the block) paired with `C_{p'}[Q(V)T, Q(V)B]`,
and of the mean over the readers of the value differences: `Δ_T` minus its first-order part
`valKernel` (on the boxes in `Ω`) against `Q(V)B`, and the transported values of `T` against `Δ_B`
(`lem:divergence-relations`). -/
theorem commRestFun_apply (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j)))
    (T : Form1 N (nn h m k j)) :
    commRestFun a V V' B Ω T = ∑ y, ∑ μ, ∑ ν, if μ < ν then
      Complex.I * (a * (2 * h + 1 : ℕ)) ^ 2 *
        (ntr (commPBil (pexp (Qstep h m k j V T) V' μ ν y) (pexp (Qstep h m k j V B) V' μ ν y) *
            (imW (plaq V' μ ν y) - meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h)
              fun z ↦ imW (plaq V μ ν z))) +
          (Fintype.card (Pts h) : ℂ)⁻¹ *
            ∑ w : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
              ntr ((commPBil (valDiff V V' T μ ν y (readerSite y μ ν w s t) -
                    (open scoped Classical in
                      if boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Ω then
                        valKernel a V y μ ν w s t (gradU a V T) else 0))
                    (pexp (Qstep h m k j V B) V' μ ν y) +
                  commPBil (fun i ↦ Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
                      (pexp T V μ ν (readerSite y μ ν w s t) i))
                    (valDiff V V' B μ ν y (readerSite y μ ν w s t))) *
                Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
                  (imW (plaq V μ ν (readerSite y μ ν w s t)))))
      else 0 := by
  classical
  rw [commRestFun_eq_sub, hessBilCommPart_eq_sum_readers hj, hessBilCommPart, commGradFun]
  simp only [LinearMap.sum_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hμν : μ < ν
  · have hW : meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h)
        (fun z ↦ imW (plaq V μ ν z)) = (Fintype.card (Pts h) : ℂ)⁻¹ •
          ∑ w : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
            Ad (uG V (up h m k j y) h (readerSite y μ ν w s t))
              (imW (plaq V μ ν (readerSite y μ ν w s t))) := rfl
    by_cases hΩ : boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Ω
    · simp only [hμν, hΩ, and_self, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, commTraceL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hW,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, ntr_sub, ntr_smul, ntr_sum, valDiff,
        ← ntr_commPBil_defect]
      simp only [sum_sub_distrib]
      ring
    · simp only [hμν, hΩ, and_false, ↓reduceIte, LinearMap.zero_apply, hW, sub_zero,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, ntr_sub, ntr_smul, ntr_sum, valDiff,
        ← ntr_commPBil_sub]
      simp only [sum_sub_distrib]
      ring
  · simp [hμν]

end MultiscaleAverages

end CoreLean
