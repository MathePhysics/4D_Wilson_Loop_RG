module

public import CoreLean.WalkIsWide
public import CoreLean.DetSetup
public import CoreLean.JacZ
public import CoreLean.ParameterExpansion

@[expose] public section

/-!
# `lem:determinant-polymers`: the functions `l_b` and the terms `E^d(X)`

For a family of walk terms `(K_ι)` from data to data and the grid of the side `a = piSide m n`:

* `sig0 b`: the cells other than `k_b` (`σ₀(b)`), and `Pb b` the type of its elements, the variables `s(Δ)`;
* `extP b t`: the parameters `s ∈ ℂ^{σ₀(b)}` as a function on the cells, `0` off `σ₀(b)`;
* `Lfun b s Φ f = Σ_ι s_ιK_ι(Φ)f`, with `s_ι` the product of `s(Δ)` over the cells of `σ₀(b)` which meet `X⁺(ω(ι))`
  (`cellParam`, `cellsP`): the operator with parameters `𝓛_b(s)` of the remark after `lem:walk-expansion-parameters`;
* `lb b s Φ = Σ_i e_i^*(π[(𝓛_b(s)(e_i1_b))(b)])`, for the basis `(e_i)` of `𝔤^c` and the projection `π` onto `𝔤^c`:
  the trace of the map `Z ↦ (𝓛_b(s)(Z1_b))(b)` of `𝔤^c` (`l_b(s)` of the core) whenever this map is linear and
  maps `𝔤^c` to itself (`lb_eq_trace`);
* `fbS b σ Φ t = l_b(t1_σ)`: `l_b` at the parameters which vanish outside `σ`;
* `Ed X Φ = -½Σ_{b ∈ S, k_b ∈ X} l_{b,σ(X,b)}`, with `l_{b,σ}` the term `eq:parameter-expansion` of the function `l_b`
  at the parameters vanishing outside `σ` (`term`), `σ(X, b)` the cells of `X` other than `k_b` (`eq:determinant-term`).
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

/-- **`σ₀(b)`**: the cells other than `k_b`. -/
def sig0 (b : SequenceIndex.LBond S) : Finset Torus := (lat_piSide_finite (S := S) hmn).toFinset.erase (kb m n b)

/-- The variables `s(Δ)`, `Δ ∈ σ₀(b)`. -/
abbrev Pb (b : SequenceIndex.LBond S) := {c : Torus // c ∈ sig0 hmn b}

/-- The parameters as a function on the cells, `0` off `σ₀(b)`. -/
def extP (b : SequenceIndex.LBond S) (t : Pb hmn b → ℂ) : Torus → ℂ :=
  fun c => if h : c ∈ sig0 hmn b then t ⟨c, h⟩ else 0

/-- `t1_σ`: the parameters which vanish outside `σ`. -/
def restrP {ι : Type*} (σ : Finset ι) (t : ι → ℂ) : ι → ℂ := fun i => if i ∈ σ then t i else 0

variable {I : Type}

/-- **The operator with parameters `𝓛_b(s)`** applied to `f`. -/
def Lfun (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E) (b : SequenceIndex.LBond S) (s : Torus → ℂ)
    (Φ : Quad S N) (f : E) : E :=
  ∑' ι, cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) s (ω ι) • K ι Φ f

/-- **`l_b(s)`**, the trace of `Z ↦ (𝓛_b(s)(Z1_b))(b)` on `𝔤^c` in the basis of `𝔤^c`. -/
def lb (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E) (b : SequenceIndex.LBond S) (s : Torus → ℂ)
    (Φ : Quad S N) : ℂ :=
  ∑ i, (basisC hG).coord i
    (projC hG (Lfun hmn ω K b s Φ (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat)) b))

/-- `l_b` at the parameters which vanish outside `σ`. -/
def fbS (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E) (b : SequenceIndex.LBond S)
    (σ : Finset (Pb hmn b)) (Φ : Quad S N) : (Pb hmn b → ℂ) → ℂ :=
  fun t => lb hG hmn ω K b (extP hmn b (restrP σ t)) Φ

/-- `σ(X, b)`: the cells of `X` other than `k_b`. -/
def sigX (X : Finset Torus) (b : SequenceIndex.LBond S) : Finset (Pb hmn b) :=
  Finset.univ.filter fun c => c.1 ∈ X

/-- **The term `E^d(X)`** (`eq:determinant-term`). -/
def Ed (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E) (Sset : Finset (SequenceIndex.LBond S))
    (X : Finset Torus) (Φ : Quad S N) : ℂ :=
  -(1 / 2) * ∑ b ∈ Sset.filter (fun b => kb m n b ∈ X),
    term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0

omit [NeZero N] in
/-- **`l_b` is the trace** of the map `Z ↦ (𝓛_b(s)(Z1_b))(b)` when this map is a linear map `T` of the matrices
which maps `𝔤^c` to itself. -/
lemma lb_eq_trace (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E) (b : SequenceIndex.LBond S) (s : Torus → ℂ) (Φ : Quad S N) (T : Mat →L[ℂ] Mat)
    (hT : ∀ Z : Mat, Lfun hmn ω K b s Φ (Pi.single (M := fun _ => Mat) b Z) b = T Z) (hTl : ∀ X ∈ G.lieC, T X ∈ G.lieC) :
    lb hG hmn ω K b s Φ = LinearMap.trace ℂ (VC hG) (restrC hG T hTl : VC hG →ₗ[ℂ] VC hG) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (basisC hG), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hT, ← res_eq_restrC hG T hTl]
  rfl

end WalkFamilies

end CoreLean
