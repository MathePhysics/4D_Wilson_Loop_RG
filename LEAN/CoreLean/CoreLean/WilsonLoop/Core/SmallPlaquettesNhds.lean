module

public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# The plaquette bound holds near the fields where it holds strictly

The plaquette bounds `|U(∂p) - 1| ≤ c_p` on a finite set of plaquettes hold near every gauge
field, and along every family of gauge fields continuous at a point, at which they hold strictly,
since the deviation of a plaquette depends continuously on the field (`continuous_plaqDev`).  In
particular the plaquette bound `|U(∂p) - 1| ≤ α (a₀/a_n)²` on the plaquettes of `Ω_n`
(`DomainSeq.HasSmallPlaquettes`, Core `def:regular-fields`(i), `eq:plaquette-regular`) holds near
every field at which it holds with a smaller constant, near the trivial field for every `α > 0`,
and so along every family of gauge fields tending to `1`, such as the configurations `e^{iz}` for
`z → 0`.

## Main statements

* `ContinuousAt.eventually_plaqDev_le`: strict plaquette bounds on finitely many plaquettes at
  `F x₀` give the bounds at `F x` for `x` near `x₀`.
* `DomainSeq.eventually_hasSmallPlaquettes_of_lt`: the bound holds near a field at which it holds
  strictly; `DomainSeq.HasSmallPlaquettes.eventually_nhds`: near a field at which it holds with a
  smaller constant.
* `DomainSeq.eventually_hasSmallPlaquettes_one`: for `α > 0` it holds near the trivial field.
* `Filter.Tendsto.eventually_hasSmallPlaquettes`: for `α > 0` it holds eventually along a family
  of fields tending to `1`.

## References

* Core `def:regular-fields`(i), `eq:plaquette-regular`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **Strict plaquette bounds are open** (Core `def:regular-fields`(i)): if a family `F` of gauge
fields is continuous at `x₀` and the plaquettes `p` of a finite set `s` satisfy
`|F(x₀)(∂p) - 1| < c_p`, then `|F(x)(∂p) - 1| ≤ c_p` on `s` for `x` near `x₀`: the deviation of
each plaquette is continuous in the field (`continuous_plaqDev`). -/
theorem _root_.ContinuousAt.eventually_plaqDev_le {X : Type*} [TopologicalSpace X] {n : ℕ}
    {F : X → GField G n} {x₀ : X} (hF : ContinuousAt F x₀) {s : Set (Site n × Fin 4 × Fin 4)}
    (hs : s.Finite) {c : Site n × Fin 4 × Fin 4 → ℝ}
    (h : ∀ p ∈ s, (plaqDev (F x₀) p : ℝ) < c p) :
    ∀ᶠ x in 𝓝 x₀, ∀ p ∈ s, (plaqDev (F x) p : ℝ) ≤ c p :=
  (eventually_all_finite hs).2 fun p hp ↦
    (((NNReal.continuous_coe.comp (continuous_plaqDev p)).continuousAt.comp hF).eventually_lt
      continuousAt_const (h p hp)).mono fun _ h ↦ h.le

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

namespace DomainSeq

variable (D : DomainSeq S e he R) (n : ℕ) {α : ℝ}

/-- **The plaquette bound is an open condition** (Core `def:regular-fields`(i)): if the plaquettes
of `U₀` with corners in `Ω_n` satisfy `|U₀(∂p) - 1| < α (a₀/a_n)²`, then every gauge field near
`U₀` has small plaquettes at the order `n` with the constant `α`
(`ContinuousAt.eventually_plaqDev_le`). -/
theorem eventually_hasSmallPlaquettes_of_lt {U₀ : GField G S.size}
    (h : ∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω n →
      (plaqDev U₀ (x, ν, ρ) : ℝ) < α * (S.spacing 0 / S.spacing n) ^ 2) :
    ∀ᶠ U in 𝓝 U₀, D.HasSmallPlaquettes n U α :=
  (continuousAt_id.eventually_plaqDev_le (s := {p | plaqCorners p.1 p.2.1 p.2.2 ⊆ D.Ω n})
    (Set.toFinite _) fun p hp ↦ h p.1 p.2.1 p.2.2 hp).mono fun _ hU x ν ρ hx ↦ hU (x, ν, ρ) hx

/-- **Small plaquettes hold near the trivial field** (Core `def:regular-fields`(i)): for `α > 0`,
every gauge field near `1` has small plaquettes at the order `n` with the constant `α`, since the
plaquettes of `1` are `1` (`plaqDev_one`). -/
theorem eventually_hasSmallPlaquettes_one (hα : 0 < α) :
    ∀ᶠ U in 𝓝 (1 : GField G S.size), D.HasSmallPlaquettes n U α :=
  D.eventually_hasSmallPlaquettes_of_lt n fun x ν ρ _ ↦ by
    have := S.spacing_pos 0
    have := S.spacing_pos n
    rw [plaqDev_one, NNReal.coe_zero]
    positivity

variable {D n}

/-- **Small plaquettes with a smaller constant hold nearby** (Core `def:regular-fields`(i)): if
`U₀` has small plaquettes at the order `n` with the constant `α₀ < α`, then so does every gauge
field near `U₀` with the constant `α` (`eventually_hasSmallPlaquettes_of_lt`). -/
theorem HasSmallPlaquettes.eventually_nhds {U₀ : GField G S.size} {α₀ : ℝ}
    (h : D.HasSmallPlaquettes n U₀ α₀) (hα : α₀ < α) :
    ∀ᶠ U in 𝓝 U₀, D.HasSmallPlaquettes n U α :=
  D.eventually_hasSmallPlaquettes_of_lt n fun x ν ρ hx ↦ (h x ν ρ hx).trans_lt <|
    mul_lt_mul_of_pos_right hα (pow_pos (div_pos (S.spacing_pos 0) (S.spacing_pos n)) 2)

end DomainSeq

/-- **Small plaquettes hold along a family of gauge fields tending to `1`**
(`DomainSeq.eventually_hasSmallPlaquettes_one`): for `α > 0`, eventually along `l` the fields have
small plaquettes at the order `n` with the constant `α`. -/
theorem _root_.Filter.Tendsto.eventually_hasSmallPlaquettes {ι : Type*} {l : Filter ι}
    {U : ι → GField G S.size} (hU : Tendsto U l (𝓝 1)) (D : DomainSeq S e he R) (n : ℕ) {α : ℝ}
    (hα : 0 < α) : ∀ᶠ i in l, D.HasSmallPlaquettes n (U i) α :=
  hU.eventually (D.eventually_hasSmallPlaquettes_one n hα)

end CoreLean.WilsonLoop
