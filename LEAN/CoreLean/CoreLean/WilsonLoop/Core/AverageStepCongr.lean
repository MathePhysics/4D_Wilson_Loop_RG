module

public import CoreLean.WilsonLoop.Core.BlockBoxes
public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.RegularAverages
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# The averages of one step read the configuration near a site

The average `M(U)`, the average `Q'(U)` of `0`-forms and the average `Q^{(2)}(U)` of `2`-forms of
one step, at a site `y` of `T^{(j+1)}`, read the configuration `U` of `T^{(j)}` only on the bonds
near the centre `Ly` of the block of `y`, within `4L` lattice units, `L = 2h + 1`.
So two configurations which agree on the bonds of a set `Y` containing the sites within `4L` of
`Ly` have the same averages at `y`.  This holds in particular if `Y` contains the sites within `6L`
of `Ly`, the collar of `IsRegularAverage`.

## Main statements

* `LatticePaths.hol_congr_of_chain`: the transport along a path reads the configuration within the
  length of the path of its first point.
* `MultiscaleAverages.avgM_congr_of_near`: the average `M(U)` reads the sites within `3h + 1` of
  `Ly`.
* `MultiscaleAverages.QpStep_congr_of_dinf_le`, `MultiscaleAverages.Q2step_congr_of_dinf_le`: the
  averages `Q'(U)` and `Q^{(2)}(U)` at `y`, with the radius `4L`.
* `MultiscaleAverages.uG_congr_of_dinf_le`: the transports of the plaquettes in `Q^{(2)}(U)`.
* `MultiscaleAverages.avgM_congr_of_collar`, `MultiscaleAverages.QpStep_congr_of_collar`,
  `MultiscaleAverages.Q2step_congr_of_collar`, `MultiscaleAverages.uG_congr_of_collar`: the same
  with the radius `6L` of the collar.

## References

* Core `def:average`, `eq:block-average`, `prop:relative-average`(i).
* Supplement `eq:two-form-average`, `lem:regular-averages`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Blocks LatticePaths WilsonLoop

variable {N : ℕ}

/-- **The transport along a path reads the configuration near its first point**: two
configurations which agree on the bonds of a set `Y` containing the sites within the length of the
path of its first point have the same transport. -/
theorem LatticePaths.hol_congr_of_chain {n : ℕ} [NeZero n] {U U' : Config N n}
    {Y : Finset (Site n)} (hU : EqOnBondsIn Y U U') {y : Site n} {π : List (Bond n)}
    (hπ : Chain y π) (hY : ∀ x, dinf x y ≤ π.length → x ∈ Y) : U.hol π = U'.hol π :=
  Config.hol_congr hU fun b hb ↦
    have h := (MultiscaleAverages.IsRegularAverage.dinf_le_length_of_chain π y hπ).1 b hb
    ⟨hY _ h.1, hY _ h.2⟩

namespace MultiscaleAverages

open SequenceOperators RelativeAverage AxialReference RegularAverages BlockPaths

variable {h m k j : ℕ}

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-- The centre of a block lies in the block. -/
private theorem bm_self_of_le {n : ℕ} [NeZero n] (hn : 4 * h + 2 ≤ n) (y : Site n) : Bm y h y := by
  simpa only [ofs_zero] using bm_ofs hn (y := y) (inM_zero h)

variable {U U' : Config N (nn h m k j)} {Y : Finset (Site (nn h m k j))}
  {y : Site (nn h m k (j + 1))}

/-! ### The sites which the averages read -/

/-- **`M(U)` at a bond from `y`** (Core `prop:relative-average`(i), `lem:average`(ii)) reads `U` on
the bonds between the sites within `3h + 1` of `Ly`, which contain the two blocks of the bond. -/
theorem avgM_congr_of_near (hn : 4 * h + 2 ≤ Fine) (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 3 * h + 1 → x ∈ Y) (κ : Fin 4) :
    avgM U (up h m k j y) κ h = avgM U' (up h m k j y) κ h :=
  avgM_local hn fun ν z hz hz' ↦
    hU (ν, z) (mem_bondsIn.2 ⟨hY z (dinf_le_of_inBoxB_up hz), hY _ (dinf_le_of_inBoxB_up hz')⟩)

/-- **`Q'(U)ψ` at `y`** (Core `eq:block-average`) reads `U` within `4L` of the centre
of the block of `y`. -/
theorem QpStep_congr_of_dinf_le (hn : 4 * h + 2 ≤ Fine) (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 4 * (2 * h + 1) → x ∈ Y) (ψ : Form0 N Fine) :
    QpStep h m k j U ψ y = QpStep h m k j U' ψ y := by
  have hmem {z} (hz : Bm (up h m k j y) h z) : z ∈ Y :=
    hY z ((dinf_le_of_inBoxB (κ := 0) (Or.inl hz) (Or.inl (bm_self_of_le hn _))).trans (by omega))
  rw [QpStep_apply, QpStep_apply]
  exact RelativeAverage.blockAvg_congr hn
    (fun ρ z hz hz' ↦ hU (ρ, z) (mem_bondsIn.2 ⟨hmem hz, hmem hz'⟩)) fun _ _ ↦ rfl

/-- The transport of a term of the average of a `2`-form at `y` reads `U` within `4L` of
the centre of the block of `y`. -/
theorem uG_congr_of_dinf_le (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 4 * (2 * h + 1) → x ∈ Y) {v : Fin 4 → ℤ} (hv : InM h v)
    (μ ν : Fin 4) {p q : ℕ} (hp : p < 2 * h + 1) (hq : q < 2 * h + 1) :
    uG U (up h m k j y) h (ofs (up h m k j y) v + p • unit _ μ + q • unit _ ν) =
      uG U' (up h m k j y) h (ofs (up h m k j y) v + p • unit _ μ + q • unit _ ν) := by
  have hw := sum_natAbs_rep_le (up h m k j y) μ ν hv hp hq
  have hc := (chain_endpt_stair (up h m k j y) (rep (up h m k j y) h
    (ofs (up h m k j y) (v + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ)))) [0, 1, 2, 3] 0).1
  rw [ofs_zero] at hc
  rw [← ofs_sq, uG_eq_hol_stair U (up h m k j y), uG_eq_hol_stair U' (up h m k j y)]
  refine hol_congr_of_chain hU hc fun z hz ↦ hY z (hz.trans ?_)
  rw [length_stair]
  rw [Fin.sum_univ_four] at hw
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **`Q^{(2)}(U)K` at `y`** (Supplement `eq:two-form-average`) reads `U` within `4L` of the
centre of the block of `y`, and its component `(μ, ν)` reads only this component of `K`. -/
theorem Q2step_congr_of_dinf_le (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 4 * (2 * h + 1) → x ∈ Y) {K K' : Form2 N Fine}
    {μ ν : Fin 4} (hK : K μ ν = K' μ ν) :
    Q2step h m k j U K μ ν y = Q2step h m k j U' K' μ ν y := by
  rw [Q2step_apply, Q2step_apply, meanTransport, meanTransport, hK]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p hp ↦
    Finset.sum_congr rfl fun q hq ↦ ?_))
  rw [uG_congr_of_dinf_le hU hY (offP_inM h x) μ ν (Finset.mem_range.1 hp) (Finset.mem_range.1 hq)]

/-! ### The collar of a regular average -/

/-- The sites within `4L` of the centre of a block lie in a set which contains its collar. -/
private theorem mem_of_dinf_le_of_collar
    (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y) (x : Site Fine)
    (hx : dinf x (up h m k j y) ≤ 4 * (2 * h + 1)) : x ∈ Y :=
  hY x (hx.trans (by omega))

/-- **`M(U)` at a bond from `y`** reads `U` in the collar of `y`. -/
theorem avgM_congr_of_collar (hn : 4 * h + 2 ≤ Fine) (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y) (κ : Fin 4) :
    avgM U (up h m k j y) κ h = avgM U' (up h m k j y) κ h :=
  avgM_congr_of_near hn hU (fun x hx ↦ hY x (hx.trans (by omega))) κ

/-- **`Q'(U)ψ` at `y`** (Core `eq:block-average`) reads `U` in the collar of `y`. -/
theorem QpStep_congr_of_collar (hn : 4 * h + 2 ≤ Fine) (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y) (ψ : Form0 N Fine) :
    QpStep h m k j U ψ y = QpStep h m k j U' ψ y :=
  QpStep_congr_of_dinf_le hn hU (mem_of_dinf_le_of_collar hY) ψ

/-- The transport of a term of the average of a `2`-form at `y` reads `U` in the collar of `y`. -/
theorem uG_congr_of_collar (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y) {v : Fin 4 → ℤ} (hv : InM h v)
    (μ ν : Fin 4) {p q : ℕ} (hp : p < 2 * h + 1) (hq : q < 2 * h + 1) :
    uG U (up h m k j y) h (ofs (up h m k j y) v + p • unit _ μ + q • unit _ ν) =
      uG U' (up h m k j y) h (ofs (up h m k j y) v + p • unit _ μ + q • unit _ ν) :=
  uG_congr_of_dinf_le hU (mem_of_dinf_le_of_collar hY) hv μ ν hp hq

/-- **`Q^{(2)}(U)K` at `y`** (Supplement `eq:two-form-average`) reads `U` in the collar of `y`, and
its component `(μ, ν)` reads only this component of `K`. -/
theorem Q2step_congr_of_collar (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m k j y) ≤ 6 * (2 * h + 1) → x ∈ Y) {K K' : Form2 N Fine}
    {μ ν : Fin 4} (hK : K μ ν = K' μ ν) :
    Q2step h m k j U K μ ν y = Q2step h m k j U' K' μ ν y :=
  Q2step_congr_of_dinf_le hU (mem_of_dinf_le_of_collar hY) hK

end MultiscaleAverages

end CoreLean
