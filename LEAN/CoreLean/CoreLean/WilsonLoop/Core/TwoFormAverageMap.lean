module

public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# The average `Q^{(2)}_1` of `2`-forms as a linear map

The transport of `2`-forms along an equality of lattice sizes, the average `Q^{(2)}` of `2`-forms
of one step as a complex linear map, and the first average `Q^{(2)}_1` from `T^{(-1)}` to `T^{(0)}`
of a step of two runs (Supplement `lem:curl-average`, `def:two-run-step`(ii)).

## Main definitions

* `Form2.cast`, `Form2.castₗ`: the transport of `2`-forms along `n = n'`.
* `MultiscaleAverages.Q2stepₗ`: the average `Q^{(2)}` of one step, as a linear map.
* `MultiscaleAverages.firstQ2`: the map `Q^{(2)}_1` of a step of two runs.

## References

* Supplement `lem:curl-average`, `def:two-run-step`(ii), `eq:divergence-source-map`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

/-! ### The transport of `2`-forms -/

namespace Form2

variable {N n n' : ℕ}

/-- **A `2`-form of the lattice with `n` sites per side as a `2`-form of the lattice with `n' = n`
sites per side.** -/
def cast (h : n = n') (K : Form2 N n) : Form2 N n' :=
  h ▸ K

/-- The transported `2`-form at the transported site is the `2`-form at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (K : Form2 N n) (μ ν : Fin 4) (x : Site n) :
    Form2.cast h K μ ν (x.cast h) = K μ ν x := by
  subst h
  rfl

/-- The value of a transported `2`-form at a site is its value at the site transported back. -/
theorem cast_apply_eq (h : n = n') (K : Form2 N n) (μ ν : Fin 4) (x : Site n') :
    Form2.cast h K μ ν x = K μ ν (x.cast h.symm) := by
  subst h
  rfl

/-- The transport of `2`-forms along an equality of sizes, as a complex linear equivalence. -/
def castₗ (h : n = n') : Form2 N n ≃ₗ[ℂ] Form2 N n' where
  toFun := Form2.cast h
  invFun := Form2.cast h.symm
  map_add' K K' := by subst h; rfl
  map_smul' c K := by subst h; rfl
  left_inv K := by subst h; rfl
  right_inv K := by subst h; rfl

@[simp]
theorem castₗ_apply (h : n = n') (K : Form2 N n) : castₗ h K = Form2.cast h K :=
  rfl

end Form2

/-! ### The average of `2`-forms of one step -/

namespace MultiscaleAverages

variable {N h m k : ℕ}

/-- **The average `Q^{(2)}` of `2`-forms of one step** (Supplement `lem:curl-average`), with the
transports of `V`, as a linear map. -/
def Q2stepₗ (h m k j : ℕ) (V : Config N (nn h m k j)) :
    Form2 N (nn h m k j) →ₗ[ℂ] Form2 N (nn h m k (j + 1)) where
  toFun := Q2step h m k j V
  map_add' F F' := by
    funext μ ν y
    simp only [Q2step_apply, WilsonLoop.meanTransport, Pi.add_apply, Ad_add, Finset.sum_add_distrib,
      smul_add]
  map_smul' c F := by
    funext μ ν y
    simp only [Q2step_apply, WilsonLoop.meanTransport, Pi.smul_apply, Ad_smul, ← Finset.smul_sum,
      smul_comm c, RingHom.id_apply]

@[simp]
theorem Q2stepₗ_apply (j : ℕ) (V : Config N (nn h m k j)) (F : Form2 N (nn h m k j)) :
    Q2stepₗ h m k j V F = Q2step h m k j V F :=
  rfl

/-- **`Q^{(2)}_1 = Q^{(2)}(U)`**, the average of `2`-forms from `T^{(-1)}` to `T^{(0)}`, with the
transports of `U` (Supplement `def:two-run-step`(ii)). -/
def firstQ2 (U : Config N (nn h m (k + 1) 0)) :
    Form2 N (nn h m (k + 1) 0) →ₗ[ℂ] Form2 N (nn h m k 0) :=
  (Form2.castₗ (nn_succ_succ h m k 0)).toLinearMap ∘ₗ Q2stepₗ h m (k + 1) 0 U

theorem firstQ2_apply (U : Config N (nn h m (k + 1) 0)) (K : Form2 N (nn h m (k + 1) 0)) :
    firstQ2 U K = Form2.cast (nn_succ_succ h m k 0) (Q2step h m (k + 1) 0 U K) :=
  rfl

end MultiscaleAverages

end CoreLean
