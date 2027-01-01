module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.FirstAverageBounds
public import CoreLean.WilsonLoop.Core.FirstMovedData
public import CoreLean.WilsonLoop.Core.FirstRemainderLocal
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.TwoLatticeCurrentSteps
public import CoreLean.WilsonLoop.Core.TwoLatticeProducts

/-!
# The current of a field on two lattices

Supplement `S-lem:two-lattice-current`, at the trivial gauge field `U^B = 1`.  For a form `𝐀` on
`T^{(-1)}` whose three numbers on the `ℓ^∞`-neighbourhood `S⁺` of radius `6a₀` of a set `S` of
sites of `T^{(0)}` are at most `ϱ` (`IsFieldOfSize` and `HolderBoundOn`, at the scale `j + 1` of the
fine grid, which is the scale `j` of the coarse one), the first remainder `r₁(𝐀)`, the average
`Q₁𝐀` and the field `Y(𝐀) = Q₁𝐀 + r₁(𝐀)` of `eq:moved-average-field` are small near `S`, and the
remainder of the current of `Y(𝐀)` on `T^{(0)}` is the transpose of the lift of the remainder of
the current of `𝐀` on `T^{(-1)}`, up to `O((a₀/a_j)^{β_d} ϱ²)`.

## Main statements

* `exists_twoLatticeCurrent_remainder`: (i), the three numbers of `r₁(𝐀)`.
* `firstQ_one_apply_mem`, `isFieldOfSizeOn_firstQ_one`, `holderBoundOn_firstQ_one`: (ii) for
  `Q₁𝐀`.
* `exists_twoLatticeCurrent_movedField`: (ii) for `Y(𝐀)`.
* `exists_twoLatticeCurrent_data`: the data of `Y(𝐀)` and of `𝐀` at nearby bonds are close
  (the proof of (iii), Step 3).
* `IsFieldOfSizeOn.currentStarBound`: the bounds on the star of a bond from the size of a form;
  `pow_three_mul_norm_currentRemainder_sub_le_of_currentStarBound`: Step 3 for two forms on two
  grids; `exists_twoLatticeCurrent_bond`: Step 3 at a pair of bonds.
* `exists_twoLatticeCurrent_current`: (iii), for the transpose of every lift with real weights of
  the mass `L⁴` at each coarse bond (Step 4).
* `exists_twoLatticeCurrent`: the lemma, (i), (ii) and (iii).

## Implementation notes

* The lattices are those of the first step of run B, in the grids of `lem:change-of-base`:
  `T^{(-1)}` is the lattice `nn h m (k + 1) 0` of the grid `ChangeOfBase.grid h m (k + 1)`,
  `T^{(0)}` the lattice `nn h m (k + 1) 1` of its sites `y`, and the forms of run A live on the
  lattice `nn h m k 0` of the grid `ChangeOfBase.grid h m k`, at the sites `y.cast _`.  The unit
  is `a_j`, the spacing `j + 1` of the fine grid and `j` of the coarse one.
* The transpose of the lift is given by its weights, as in `lem:two-lattice-products`:
  `(𝓛ᵀg)(μ, y) = L⁻⁴ Σ_b w(μ, b, y) g(μ, b)` (`unitTranspose`). (iii) assumes only what Steps 3
  and 4 use: the range `3a₀` (`IsUnitStencil.range`), the coarse mass `Σ_b w(μ, b, y) = L⁴` and
  the coarse variation `Σ_b |w(μ, b, y)| ≤ C_𝓛 L⁴`.
* The values of `r₁(𝐀)` and `Q₁𝐀` near `S` lie in `𝔤^c`; Step 3 reads `𝔤^c` only near the bond.
* **The Hölder quotients are local** (`HolderBoundOn`): a Hölder quotient "formed on a set" `X`
  runs over the pairs `x, x'` of sites of `X` for which the smallest box containing the cells of
  the two components lies in `X`, as Supplement `def:regular-families` fixes for the norms formed
  on `X⁺` and Core `def:local-divergence-form` for those formed on a domain.  The hypothesis on
  `𝐀` is the quotient formed on `S⁺`, and the conclusions of (i) and (ii) are the quotients formed
  on the sites within the distance `3a₀` of `S`, `runANbhd S 3`.  Thus a pair of these sites whose
  box leaves `runANbhd S 3` is not counted.  This is the reading the lemma needs where it is used:
  the proof of (iii) reads the quotients on the star of a bond and over pairs within `7a₀` of a
  site of `S`, and `S-lem:difference-trivial-base` reads the quotients of `Y(𝐀)` and of
  `∂r₁(𝐀)` formed on a domain `X` with `S⁺ ⊆ X⁺` (Core `def:local-divergence-form`).  The
  endpoint reading, all pairs of the set, would not follow from the local hypothesis: when `S`
  has two distant points, the hypothesis does not relate the values of `𝐀` near the two.

## References

* Supplement `S-lem:two-lattice-current`, `eq:moved-average-field`, `lem:form-lift`(iv),
  `lem:two-lattice-products`.
* Core `lem:current-expansion`, `eq:current-remainder`, `eq:holder`, `prop:relative-average`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages LatticePaths Transports Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The neighbourhoods of `S` on the two lattices -/

section Nbhd

variable {h m k : ℕ}

/-- **The sites of `T^{(-1)}` within the `ℓ^∞`-distance `ρ` of a set `S` of sites of `T^{(0)}`**, in
the units of `T^{(-1)}`: the neighbourhood of the sites `Ly`, `y ∈ S`.  For `ρ = 6L` it is the set
`S⁺` of Supplement `S-lem:two-lattice-current`. -/
def liftNbhd (S : Finset (Site (nn h m (k + 1) 1))) (ρ : ℕ) : Finset (Site (nn h m (k + 1) 0)) :=
  siteNbhd (S.image (up h m (k + 1) 0)) ρ

theorem mem_liftNbhd {S : Finset (Site (nn h m (k + 1) 1))} {ρ : ℕ} {x : Site (nn h m (k + 1) 0)} :
    x ∈ liftNbhd S ρ ↔ ∃ y ∈ S, dinf x (up h m (k + 1) 0 y) ≤ ρ := by
  simp [liftNbhd]

/-- **The sites of the lattice of run A within the `ℓ^∞`-distance `ρ` of a set `S` of sites of
`T^{(0)}`**, read on the lattice `nn h m k 0` of run A. -/
def runANbhd (S : Finset (Site (nn h m (k + 1) 1))) (ρ : ℕ) : Finset (Site (nn h m k 0)) :=
  siteNbhd (S.map (Site.castEquiv (nn_succ_succ h m k 0)).toEmbedding) ρ

theorem mem_runANbhd {S : Finset (Site (nn h m (k + 1) 1))} {ρ : ℕ} {x : Site (nn h m k 0)} :
    x ∈ runANbhd S ρ ↔ ∃ y ∈ S, dinf x (y.cast (nn_succ_succ h m k 0)) ≤ ρ := by
  simp only [runANbhd, mem_siteNbhd, mem_map, Equiv.coe_toEmbedding, Site.castEquiv_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hd⟩
    exact ⟨y, hy, hd⟩
  · rintro ⟨y, hy, hd⟩
    exact ⟨_, ⟨y, hy, rfl⟩, hd⟩

/-- **The ball of radius `3L` about the lift of a site within `3a₀` of `S` lies in `S⁺`**: for a
site `y` of `T^{(0)}` within the distance `3a₀` of `S`, the sites of `T^{(-1)}` within `3L` of `Ly`
are within `6L` of the lift of `S`. -/
theorem siteBox_up_subset_liftNbhd {S : Finset (Site (nn h m (k + 1) 1))}
    {y : Site (nn h m (k + 1) 1)} (hy : y.cast (nn_succ_succ h m k 0) ∈ runANbhd S 3) :
    siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)) ⊆ liftNbhd S (6 * (2 * h + 1)) := by
  intro z hz
  obtain ⟨s, hs, hd⟩ := mem_runANbhd.1 hy
  rw [dinf_cast] at hd
  have hup := (dinf_up_le (k := k + 1) (j := 0) (by omega) y s).trans
    (Nat.mul_le_mul_left (2 * h + 1) hd)
  refine mem_liftNbhd.2 ⟨s, hs, (Blocks.dinf_triangle z (up h m (k + 1) 0 y) _).trans ?_⟩
  have := mem_siteBox.1 hz
  omega

end Nbhd

/-! ### The pieces of the lemma -/

variable [NeZero N]

/-- **(i): the first remainder at the trivial gauge field** (Supplement
`S-lem:two-lattice-current`(i), from `lem:moved-average`(iii) at `U = 1`): if the two suprema of
`𝐀` on `S⁺` are at most `ϱ ≤ c`, then at the bonds of `T^{(0)}` which begin within the distance
`3a₀` of `S`, and at the sites there, `a_j‖r₁(𝐀)‖` and `a_j²‖∇r₁(𝐀)‖` are at most
`C (a₀/a_j) ϱ²`, and `a_j²‖∇r₁(𝐀)‖^{(j)}_β ≤ C (a₀/a_j)^{1-β} ϱ²`, the Hölder quotient formed on
these sites (over the pairs whose box of cells lies there; see the module docstring); its values
there lie in `𝔤^c`. -/
theorem exists_twoLatticeCurrent_remainder (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j
          (C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
            ϱ ^ 2)
          (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) ∧
        HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
          (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
          (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
            (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A))
          (C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^
            (1 - β) * ϱ ^ 2 / (ChangeOfBase.grid h m k).spacing j ^ 2) β ∧
        ∀ κ y, y ∈ runANbhd S 3 →
          firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A κ y ∈ G.lieC := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_firstRemainder_one_le G hGc h
  refine ⟨c, 2 * C, hc, by positivity, ?_⟩
  intro m k _ j _ ϱ hϱ S A hA hsize
  set Sc := ChangeOfBase.grid h m k
  set r := firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A
  have hq : 0 ≤ Sc.spacing 0 / Sc.spacing j :=
    div_nonneg (Sc.spacing_pos 0).le (Sc.spacing_pos j).le
  -- The three conclusions at every site within `3a₀` of `S`.
  have key : ∀ x ∈ runANbhd S 3, ∀ μ ν : Fin 4,
      Sc.spacing j * ‖r μ x‖ ≤ C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 ∧
      Sc.spacing j ^ 2 * ‖Dfw (Sc.spacing 0 : ℂ) 1 ν (r μ) x‖ ≤
        C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 ∧ r μ x ∈ G.lieC := by
    intro x hx μ ν
    obtain ⟨y, rfl⟩ : ∃ y : Site (nn h m (k + 1) 1), y.cast (nn_succ_succ h m k 0) = x :=
      ⟨_, Site.cast_cast_symm _ x⟩
    exact H j ϱ hϱ _ A hA hsize y (siteBox_up_subset_liftNbhd hx) μ ν
  have hC₂ : C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 ≤
      2 * C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hq) (sq_nonneg ϱ)
  -- A supremum bound on the first differences is a Hölder bound for every `β ≥ 0`.
  have hgrad : ∀ i : Fin 4 × Fin 4, ∀ x ∈ runANbhd S 3, ‖gradU (Sc.spacing 0 : ℂ) 1 r i x‖ ≤
      C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 / Sc.spacing j ^ 2 := fun i x hx ↦ by
    rw [le_div_iff₀ (pow_pos (Sc.spacing_pos j) 2), mul_comm]
    exact (key x hx i.2 i.1).2.1
  have e : Sc.spacing 0 / Sc.spacing j * (((2 * h + 1) ^ j : ℕ) : ℝ) ^ β =
      (Sc.spacing 0 / Sc.spacing j) ^ (1 - β) := Sc.spacing_zero_div_mul_rpow j β
  refine ⟨⟨fun b _ hb ↦ (key _ hb b.1 b.1).1.trans hC₂, fun x hx μ ν _ ↦
    (key x hx ν μ).2.1.trans hC₂⟩, ?_, fun κ y hy ↦ (key y hy κ κ).2.2⟩
  refine (HolderBoundOn.of_norm_le (LatticeKappa.IsGField.one (G := G)).gauge hβ hgrad
    hgrad).mono_const (le_of_eq ?_)
  rw [← e]
  ring


omit [NeZero N] in
/-- **(ii) for the average, the values** (Supplement `S-lem:two-lattice-current`(ii)): at `U = 1`
the average `Q₁𝐀` at a bond of `T^{(0)}` is the mean of the values of `𝐀` at the `L⁵` bonds of its
lines (`Qstep_one_apply_sum`), so it takes its values in every complex subspace in which `𝐀` takes
its values; for instance in `𝔤^c` (`GaugeGroup.lieCSubmodule`), a complex subspace when `G.lie` is
closed under addition (`GaugeGroup.LieInput`), as for the closed group of the Core
(`GaugeGroup.lieInput_of_isClosed`).  The Supplement states it near `S`; it holds at every site. -/
theorem firstQ_one_apply_mem {h m k : ℕ} {p : Submodule ℂ Mat} {A : Form1 N (nn h m (k + 1) 0)}
    (hA : ∀ κ z, A κ z ∈ p) (κ : Fin 4) (y : Site (nn h m k 0)) : firstQ 1 A κ y ∈ p := by
  rw [firstQ_apply, Form1.castₗ_apply, Form1.cast_apply_eq]
  exact Qstep_one_apply_mem hA κ _

omit [NeZero N] in
/-- **(ii) for the average, the size** (Supplement `S-lem:two-lattice-current`(ii)): at `U = 1`
the average `Q₁𝐀` at a bond of `T^{(0)}` is the mean of the values of `𝐀` at the `L⁵` bonds of its
lines, and its first difference over `a₀` the mean of the first differences of `𝐀` over `a_{-1}`
at translates of the site; so the two suprema of `Q₁𝐀` at the bonds which begin within the
distance `3a₀` of `S` and at the sites there are at most those of `𝐀` on `S⁺`.  The values of
`Q₁𝐀` are `firstQ_one_apply_mem`. -/
theorem isFieldOfSizeOn_firstQ_one {h m k : ℕ} [NeZero h] [NeZero m] {j : ℕ}
    {ϱ : ℝ} {S : Finset (Site (nn h m (k + 1) 1))} {A : Form1 N (nn h m (k + 1) 0)}
    (hsize : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1)))
      (j + 1) ϱ A) :
    IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j ϱ
        (firstQ 1 A) := by
  constructor
  · rintro ⟨ν, x⟩ - hx
    obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ h m k 0)).surjective x
    exact (hsize.firstQ_one_le (siteBox_up_subset_liftNbhd hx) ν ν).1
  · intro x hx κ ν _
    obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ h m k 0)).surjective x
    exact (hsize.firstQ_one_le (siteBox_up_subset_liftNbhd hx) κ ν).2

omit [NeZero N] in
/-- **(ii) for the average, the Hölder quotient** (Supplement `S-lem:two-lattice-current`(ii)):
the first differences of `Q₁𝐀` are means of those of `𝐀` at the translates of a pair of sites by
the same vectors, which lie in `S⁺` and have the distance `L` times that of the pair; so the
Hölder quotient of `∇Q₁𝐀` at the scale `j` formed on the sites within the distance `3a₀` of `S`
is at most that of `∇𝐀` at the scale `j + 1` formed on `S⁺` (both over the pairs whose box of
cells lies in the set; the translated box lies within `6a₀` of `S`). -/
theorem holderBoundOn_firstQ_one {h m k : ℕ} [NeZero h] [NeZero m] {j : ℕ} {c β : ℝ}
    {S : Finset (Site (nn h m (k + 1) 1))} {A : Form1 N (nn h m (k + 1) 0)}
    (hhol : HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
      ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A) c β) :
    HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 (firstQ 1 A)) c β :=
  hhol.gradU_firstQ_one

/-- **The data of `Y(𝐀)` and of `𝐀` at nearby bonds** (Supplement `S-lem:two-lattice-current`
(iii), Step 3): at a site `y ∈ S` of `T^{(0)}` and a site `b` of `T^{(-1)}` within the distance
`3a₀` of `Ly`, the values of `Y(𝐀)` at `y` differ from those of `𝐀` at `b` by
`a_j⁻¹ C (a₀/a_j) ϱ` (the mean `Q₁𝐀` is joined to `b` by paths of at most `24L` fine bonds, and
`r₁(𝐀)` is `O((a₀/a_j) ϱ²)`), and their first differences by `a_j⁻² C (a₀/a_j)^β ϱ` (`eq:holder`
between `Ly` and each site, at the `ℓ¹`-distance at most `12a₀`, or twice the supremum if this
distance exceeds `a_j`).  For the average see `IsFieldOfSize.firstQ_one_sub_le`. -/
theorem exists_twoLatticeCurrent_data (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
        ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
        (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
        (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
      ∀ y ∈ S, ∀ b : Site (nn h m (k + 1) 0), dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1) →
      ∀ κ l : Fin 4,
        (ChangeOfBase.grid h m k).spacing j *
            ‖firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A κ
              (y.cast (nn_succ_succ h m k 0)) - A κ b‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) * ϱ ∧
        (ChangeOfBase.grid h m k).spacing j ^ 2 *
            ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ
                (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A l)
                (y.cast (nn_succ_succ h m k 0)) -
              Dfw ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 κ (A l) b‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
            ϱ := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_twoLatticeCurrent_remainder G hGc h hβ
  refine ⟨min c 1, 48 + C, lt_min hc one_pos, by positivity, ?_⟩
  intro m k _ j hj ϱ hϱ S A hA hsize hhol y hy b hb κ l
  have hr := (H j hj ϱ (hϱ.trans (min_le_left _ _)) S A hA hsize).1
  -- the corners of the plaquettes at `y` lie within `2a₀` of `S`
  have hX {z : Site (nn h m k 0)} (hz : dinf z (y.cast (nn_succ_succ h m k 0)) ≤ 2) :
      z ∈ runANbhd S 5 := mem_runANbhd.2 ⟨y, hy, hz.trans (by norm_num)⟩
  have hT : y.cast (nn_succ_succ h m k 0) ∈ runANbhd S 3 := mem_runANbhd.2 ⟨y, hy, by simp⟩
  have h₀ : y.cast (nn_succ_succ h m k 0) ∈ runANbhd S 5 := hX (by simp)
  have h₁ (μ : Fin 4) := dinf_add_unit (y.cast (nn_succ_succ h m k 0)) μ
  exact hsize.firstMovedField_one_sub_le hβ hβ₁ hhol hy hb (hϱ.trans (min_le_right _ _)) hC
    (hr.A_le (κ, _) (mem_bondsIn.2 ⟨h₀, hX ((h₁ κ).trans one_le_two)⟩) hT)
    (hr.grad_le _ hT κ l (plaqCorners_subset_iff.2 ⟨h₀, hX ((h₁ κ).trans one_le_two),
      hX ((h₁ l).trans one_le_two),
      hX ((dinf_triangle _ _ _).trans (add_le_add (dinf_add_unit _ l) (h₁ κ)))⟩))


omit [NeZero N] in
/-- **The sizes add**: the two suprema are seminorms. -/
theorem IsFieldOfSizeOn.add {S : Scales} {U : Config N S.size} {X T : Finset (Site S.size)} {i : ℕ}
    {ρ ρ' : ℝ} {A A' : Form1 N S.size} (h : IsFieldOfSizeOn S U X T i ρ A)
    (h' : IsFieldOfSizeOn S U X T i ρ' A') : IsFieldOfSizeOn S U X T i (ρ + ρ') (A + A') where
  A_le b hb hT := by
    rw [Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (S.spacing_pos i).le).trans
      (by rw [mul_add]; exact add_le_add (h.A_le b hb hT) (h'.A_le b hb hT))
  grad_le x hx μ ν hp := by
    have e : Dfw (S.spacing 0 : ℂ) U μ ((A + A') ν) x =
        Dfw (S.spacing 0 : ℂ) U μ (A ν) x + Dfw (S.spacing 0 : ℂ) U μ (A' ν) x :=
      congrFun (map_add (DfwLinearMap (S.spacing 0 : ℂ) U μ) (A ν) (A' ν)) x
    rw [e]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.grad_le x hx μ ν hp) (h'.grad_le x hx μ ν hp))

/-- **(ii) for the field `Y(𝐀) = Q₁𝐀 + r₁(𝐀)`** (Supplement `S-lem:two-lattice-current`(ii)): the
two suprema of `Y(𝐀)` at the bonds which begin within the distance `3a₀` of `S` and at the sites
there are at most `(1 + Cϱ)ϱ`, and so is its Hölder quotient formed on these sites if that of `𝐀`
formed on `S⁺` is at most `ϱ` (over the pairs whose box of cells lies in the set; see the module
docstring); `Cϱ ≤ 1` for `ϱ ≤ c`, and the values of `Y(𝐀)` there lie in `𝔤^c`. -/
theorem exists_twoLatticeCurrent_movedField (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ c * C ≤ 1 ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ,
      ϱ ≤ c → ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j
          ((1 + C * ϱ) * ϱ)
          (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) ∧
        (HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
            ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
            (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
            (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
          HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
            (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
            (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
              (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A))
            ((1 + C * ϱ) * ϱ / (ChangeOfBase.grid h m k).spacing j ^ 2) β) ∧
        ∀ κ y, y ∈ runANbhd S 3 →
          firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A κ y ∈ G.lieC := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_twoLatticeCurrent_remainder G hGc h hβ
  refine ⟨min c (1 / (C + 1)), C, lt_min hc (by positivity), hC, ?_, ?_⟩
  · calc min c (1 / (C + 1)) * C ≤ 1 / (C + 1) * C := by gcongr; exact min_le_right _ _
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  intro m k _ j hj ϱ hϱ S A hA hsize
  have ha : ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((ChangeOfBase.grid h m (k + 1)).spacing_pos 0).ne'
  have hY := firstMovedField_eq 1 _ A ha
  obtain ⟨hr, hrh, hrC⟩ := H j hj ϱ (hϱ.trans (min_le_left _ _)) S A hA hsize
  have hQ := isFieldOfSizeOn_firstQ_one hsize
  have hq := (ChangeOfBase.grid h m k).spacing_zero_div_le_one j
  have hq₀ := (ChangeOfBase.grid h m k).spacing_zero_div_nonneg j
  have hϱ2 : C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
      ϱ ^ 2 ≤ C * ϱ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hq hC
    nlinarith [sq_nonneg ϱ]
  have hY₀ := hY
  generalize firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A = Y at hY ⊢
  subst hY
  have hle : ϱ + C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
      ϱ ^ 2 ≤ (1 + C * ϱ) * ϱ := by nlinarith
  have hYs := hQ.add hr
  refine ⟨hY₀ ▸ hYs.mono_const hle, fun hhol ↦ ?_, fun κ y hy ↦
    (GaugeGroup.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hGc)).add_mem
      (firstQ_one_apply_mem hA κ y) (hrC κ y hy)⟩
  have hQh := holderBoundOn_firstQ_one hhol
  rw [(ChangeOfBase.isShift_grid h m k).spacing_succ] at hQh
  rw [show gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
      (firstQ 1 A + firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) =
      gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 (firstQ 1 A) +
        gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
          (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) from
    map_add (gradULinearMap ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1) _ _]
  refine (hQh.add hrh).mono_const ?_
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  have hqβ : ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^
      (1 - β) ≤ 1 := Real.rpow_le_one hq₀ hq (by linarith)
  rw [← add_div]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hqβ (mul_nonneg hC (sq_nonneg ϱ))]

/-! ### The data on the star of a bond -/

section Star

variable {n : ℕ} [NeZero n]

/-- The ball of radius `d` about a site within the distance `r` of `P` lies within the distance
`r + d` of `P`. -/
theorem siteBox_subset_siteNbhd {P : Finset (Site n)} {r d ρ : ℕ} {x : Site n}
    (hx : x ∈ siteNbhd P r) (hρ : r + d ≤ ρ) : siteBox x d ⊆ siteNbhd P ρ := fun z hz ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  exact mem_siteNbhd.2 ⟨y, hy, (dinf_triangle z x y).trans (by rw [mem_siteBox] at hz; omega)⟩

/-- The offsets of a site by at most `d` in each coordinate lie in its ball of radius `d`. -/
theorem ofs_mem_siteBox (x : Site n) {z : Fin 4 → ℤ} {d : ℕ} (hz : ∀ i, |z i| ≤ d) :
    ofs x z ∈ siteBox x d := by
  refine mem_siteBox.2 (dinf_le_iff.2 fun ν ↦ ?_)
  have e : ofs x z ν - x ν = ((z ν : ℤ) : ZMod n) := by simp [ofs]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have := hz ν
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

variable {S : Scales} {X T : Finset (Site S.size)} {i : ℕ} {ρ : ℝ} {A : Form1 N S.size}
  {x : Site S.size}

omit [NeZero N] [NeZero n] in
/-- **The values on the star of a bond at `x`** are bounded by the size of the form, if `X`
contains the ball of radius `2` about `x` and `T` that of radius `1`. -/
theorem IsFieldOfSizeOn.norm_star_le (hA : IsFieldOfSizeOn S 1 X T i ρ A)
    (hX : siteBox x 2 ⊆ X) (hT : siteBox x 1 ⊆ T) (μ : Fin 4) :
    ∀ b ∈ currentStar μ, S.spacing i * ‖A b.1 (ofs x b.2)‖ ≤ ρ := by
  intro b hb
  have h₁ : ofs x b.2 ∈ siteBox x 1 := ofs_mem_siteBox x fun ν ↦ by
    simpa using currentStar_subset_offsetBox μ hb ν
  refine hA.A_le (b.1, ofs x b.2) (mem_bondsIn.2 ⟨hX (siteBox_mono x (by omega) h₁),
    hX (mem_siteBox.2 ?_)⟩) (hT h₁)
  exact (dinf_triangle _ _ _).trans (add_le_add (dinf_add_unit _ _) (mem_siteBox.1 h₁))

omit [NeZero N] [NeZero n] in
/-- **The first differences at `x`** are bounded by the size of the form, if `X` contains the ball
of radius `2` about `x ∈ T`. -/
theorem IsFieldOfSizeOn.norm_Dfw_le (hA : IsFieldOfSizeOn S 1 X T i ρ A) (hX : siteBox x 2 ⊆ X)
    (hxT : x ∈ T) (κ l : Fin 4) :
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A l) x‖ ≤ ρ := by
  have h₁ (z : Site S.size) (μ : Fin 4) (hz : dinf z x ≤ 1) : z + unit _ μ ∈ X :=
    hX (mem_siteBox.2 ((dinf_triangle _ z _).trans (by have := dinf_add_unit z μ; omega)))
  exact hA.grad_le x hxT κ l (plaqCorners_subset_iff.2 ⟨hX (self_mem_siteBox _ _),
    h₁ x κ (by simp), h₁ x l (by simp), h₁ _ l (dinf_add_unit x κ)⟩)

end Star

/-! ### Step 3 for two forms of bounded size -/

omit [NeZero N] in
/-- **The bounds on the star of a bond from the size of a form** (Supplement
`S-lem:two-lattice-current` (iii), Step 3): if the size of a form at the scale `i` is at most
`ρ ≤ ϱ` on `X ⊇ B(x, 2)` at `T ⊇ B(x, 1)`, the Hölder quotient of its gradient at the scale `L^i`
is at most `c` with `a_i² c ≤ ϱ` on `X₁ ⊇ B(x, 2)` at `x`, and its values on `B(x, 2)` lie in
`𝔤^c`, then it has the bounds `CurrentStarBound` at every bond `(μ, x)`, in the unit `a_i`. -/
theorem IsFieldOfSizeOn.currentStarBound {G : GaugeGroup N} {S : Scales}
    {X T X₁ T₁ : Finset (Site S.size)} {i : ℕ} {ρ c ϱ β : ℝ} {A : Form1 N S.size}
    {x : Site S.size} (hA : IsFieldOfSizeOn S 1 X T i ρ A) (hX : siteBox x 2 ⊆ X)
    (hT : siteBox x 1 ⊆ T)
    (hH : HolderBoundOn 1 X₁ T₁ (S.L ^ i) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU (S.spacing 0 : ℂ) 1 A) c β)
    (hX₁ : siteBox x 2 ⊆ X₁) (hxT₁ : x ∈ T₁) (hC : ∀ κ, ∀ z ∈ siteBox x 2, A κ z ∈ G.lieC)
    (hρ : ρ ≤ ϱ) (hc₀ : 0 ≤ c) (hc : S.spacing i ^ 2 * c ≤ ϱ) (μ : Fin 4) :
    CurrentStarBound G (S.spacing 0) (S.spacing i) ϱ β A x μ where
  mem_lieC κ _ hz := hC κ _ (ofs_mem_siteBox x hz)
  value_le b hb := (hA.norm_star_le hX hT μ b hb).trans hρ
  diff_le κ l := (hA.norm_Dfw_le hX (hT (self_mem_siteBox x 1)) κ l).trans hρ
  diff_sub_le d hd := by
    have hd := hH.norm_Dfw_sub_le_of_mem_currentStarDiffs S.two_lt_size hc₀
      (Nat.one_le_pow _ _ S.L_pos) hxT₁ (fun z hz ↦ hX₁ (ofs_mem_siteBox x hz)) d hd
    have e : S.spacing 0 / S.spacing i = 1 / ((S.L ^ i : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow, one_div] using S.spacing_zero_div_spacing i
    rw [← e] at hd
    calc _ ≤ S.spacing i ^ 2 * (c * (S.spacing 0 / S.spacing i) ^ β) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (S.spacing 0 / S.spacing i) ^ β * (S.spacing i ^ 2 * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (S.spacing_zero_div_nonneg i) _)

/-- **Step 3 on two grids** (Supplement `S-lem:two-lattice-current` (iii), Step 3):
`pow_three_mul_norm_currentRemainder_sub_currentRemainder_le_of_data` for two forms on the grids
`S`, `S'` with the bounds `CurrentStarBound` in the unit `a_i`, `i ≥ 1`, with `a'₀ ≤ a₀`, whose
data at `x` and `x'` are within `D (a₀/a_i) ϱ` and `D (a₀/a_i)^β ϱ`. -/
theorem pow_three_mul_norm_currentRemainder_sub_le_of_currentStarBound {G : GaugeGroup N}
    (hG : G.LieInput) {S S' : Scales} {i : ℕ} {ϱ β D : ℝ} {A : Form1 N S.size}
    {A' : Form1 N S'.size} {x : Site S.size} {x' : Site S'.size} {μ : Fin 4}
    (hB : CurrentStarBound G (S.spacing 0) (S.spacing i) ϱ β A x μ)
    (hB' : CurrentStarBound G (S'.spacing 0) (S.spacing i) ϱ β A' x' μ) (hi : 1 ≤ i)
    (h₀₀ : S'.spacing 0 ≤ S.spacing 0) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hϱ₁ : ϱ ≤ 1)
    (hϱ : ϱ ≤ 1 / (48 * Real.sqrt N) / 12) (hD : 0 ≤ D)
    (hgg : ∀ κ, S.spacing i * ‖A κ x - A' κ x'‖ ≤ D * (S.spacing 0 / S.spacing i) * ϱ)
    (hHH : ∀ κ l, S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A l) x -
      Dfw (S'.spacing 0 : ℂ) 1 κ (A' l) x'‖ ≤ D * (S.spacing 0 / S.spacing i) ^ β * ϱ) :
    S.spacing i ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG 1 A μ x -
        currentRemainder (S'.spacing 0 : ℂ) hG 1 A' μ x'‖ ≤
      (72 * (512 * N) + 6 * (2304 * N * (48 * Real.sqrt N)) * D) *
        (S.spacing 0 / S.spacing i) ^ β * ϱ ^ 2 :=
  pow_three_mul_norm_currentRemainder_sub_currentRemainder_le_of_data hG S.two_lt_size
    S'.two_lt_size (S.spacing_pos 0) (S'.spacing_pos 0) (S.two_mul_spacing_zero_le hi)
    ((mul_le_mul_of_nonneg_left h₀₀ zero_le_two).trans (S.two_mul_spacing_zero_le hi)) hβ hβ₁
    hϱ₁ hϱ le_rfl (div_le_div_of_nonneg_right h₀₀ (S.spacing_pos i).le)
    (S.spacing_zero_div_le_one i) hD hB hB' hgg hHH

/-! ### (iii) -/

/-- **(iii), Step 3 at a pair of bonds** (Supplement `S-lem:two-lattice-current` (iii), Step 3):
at a site `y ∈ S` of `T^{(0)}` and a site `b` of `T^{(-1)}` within the distance `3a₀` of `Ly`,
`a_j³ ‖𝐅^A(1, Y(𝐀))(μ, y) - 𝐅^B(1, 𝐀)(μ, b)‖ ≤ C (a₀/a_j)^β ϱ²`. -/
theorem exists_twoLatticeCurrent_bond (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
        ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
        (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
        (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
      ∀ y ∈ S, ∀ b : Site (nn h m (k + 1) 0), dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1) →
      ∀ μ : Fin 4,
        (ChangeOfBase.grid h m k).spacing j ^ 3 *
            ‖currentRemainder ((ChangeOfBase.grid h m k).spacing 0 : ℂ) hG 1
                (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) μ
                (y.cast (nn_succ_succ h m k 0)) -
              currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ b‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
            ϱ ^ 2 := by
  obtain ⟨c₂, C₂, hc₂, hC₂, hcC₂, HY⟩ := exists_twoLatticeCurrent_movedField G hGc h hβ hβ₁
  obtain ⟨c₃, C₃, hc₃, hC₃, HD⟩ := exists_twoLatticeCurrent_data G hGc h hβ hβ₁
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min (min c₂ c₃) (min (1 / (48 * Real.sqrt N) / 24) (1 / 2)),
    4 * (72 * (512 * N) + 6 * (2304 * N * (48 * Real.sqrt N)) * C₃),
    lt_min (lt_min hc₂ hc₃) (lt_min (by positivity) (by norm_num)), by positivity, ?_⟩
  intro m k _ j hj ϱ hϱ S A hA hsize hhol y hy b hb μ
  have hϱ₂ : ϱ ≤ c₂ := hϱ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϱ₃ : ϱ ≤ c₃ := hϱ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hϱ₆ : ϱ ≤ 1 / (48 * Real.sqrt N) / 24 :=
    hϱ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱ₁ : ϱ ≤ 1 / 2 := hϱ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hYs, hYh, hYC⟩ := HY j hj ϱ hϱ₂ S A hA hsize
  have hD := HD j hj ϱ hϱ₃ S A hA hsize hhol y hy b hb
  -- the balls about `y` and `b`
  have hx : y.cast (nn_succ_succ h m k 0) ∈ runANbhd S 0 := mem_runANbhd.2 ⟨y, hy, by simp⟩
  have hx3 : siteBox (y.cast (nn_succ_succ h m k 0)) 2 ⊆ runANbhd S 3 :=
    siteBox_subset_siteNbhd hx (by norm_num)
  have hb₃ : b ∈ liftNbhd S (3 * (2 * h + 1)) := mem_liftNbhd.2 ⟨y, hy, hb⟩
  have hb₆ (d : ℕ) (hd : d ≤ 2) : siteBox b d ⊆ liftNbhd S (6 * (2 * h + 1)) :=
    siteBox_subset_siteNbhd hb₃ (by omega)
  have hsize' := isFieldOfSizeOn_self_iff.2 hsize
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  have hs := (ChangeOfBase.grid h m (k + 1)).spacing_pos (j + 1)
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity)
    (hsize'.norm_Dfw_le (hb₆ 2 le_rfl) (hb₆ 0 (by norm_num) (self_mem_siteBox b 0)) 0 0)
  have hYρ : (1 + C₂ * ϱ) * ϱ ≤ 2 * ϱ := by
    nlinarith [mul_le_mul_of_nonneg_left hϱ₂ hC₂]
  have hq₀ := (ChangeOfBase.grid h m k).spacing_zero_div_nonneg j
  have hBY := hYs.currentStarBound (siteBox_subset_siteNbhd hx (by norm_num))
    (siteBox_subset_siteNbhd hx (by norm_num)) (hYh hhol) hx3 (hx3 (self_mem_siteBox _ 2))
    (fun κ z hz ↦ hYC κ z (hx3 hz)) hYρ (by positivity) (by field_simp; linarith) μ (β := β)
  have hBA := hsize'.currentStarBound (hb₆ 2 le_rfl) (hb₆ 1 (by norm_num)) hhol (hb₆ 2 le_rfl)
    (hb₆ 0 (by norm_num) (self_mem_siteBox b 0)) (fun κ z _ ↦ hA κ z) (by linarith)
    (by positivity) (by field_simp; linarith) μ (ϱ := 2 * ϱ)
  rw [(ChangeOfBase.isShift_grid h m k).spacing_succ j] at hBA
  have e := pow_three_mul_norm_currentRemainder_sub_le_of_currentStarBound hG hBY hBA hj
    (ChangeOfBase.isShift_grid h m k).spacing_zero_le hβ hβ₁ (by linarith) (by linarith) hC₃
    (fun κ ↦ (hD κ κ).1.trans (by gcongr; linarith))
    (fun κ l ↦ (hD κ l).2.trans (by gcongr; linarith))
  refine e.trans (le_of_eq ?_)
  ring

/-- **(iii)** (Supplement `S-lem:two-lattice-current` (iii), Steps 3 and 4): for the transpose
`(𝓛ᵀg)(μ, y) = L⁻⁴ Σ_b w(μ, b, y) g(μ, b)` of a lift with real weights which vanish unless
`|b - Ly|_∞ ≤ 3a₀` (as for every `IsUnitStencil`), with the mass `Σ_b w(μ, b, y) = L⁴` and the
variation `Σ_b |w(μ, b, y)| ≤ C_𝓛 L⁴` at each bond of `T^{(0)}`, at every `y ∈ S`
`a_j³ ‖𝐅^A(1, Y(𝐀))(μ, y) - (𝓛ᵀ𝐅^B(1, 𝐀))(μ, y)‖ ≤ C C_𝓛 (a₀/a_j)^β ϱ²`. -/
theorem exists_twoLatticeCurrent_current (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
        ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
        (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
        (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
      ∀ (w : Fin 4 → Site (nn h m (k + 1) 0) → Site (nn h m (k + 1) 1) → ℝ) (C𝓛 : ℝ),
      (∀ μ b y, w μ b y ≠ 0 → dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) →
      (∀ μ y, ∑ b, w μ b y = ((2 * h + 1 : ℕ) : ℝ) ^ 4) →
      (∀ μ y, ∑ b, |w μ b y| ≤ C𝓛 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) →
      ∀ μ : Fin 4, ∀ y ∈ S,
        (ChangeOfBase.grid h m k).spacing j ^ 3 *
            ‖currentRemainder ((ChangeOfBase.grid h m k).spacing 0 : ℂ) hG 1
                (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) μ
                (y.cast (nn_succ_succ h m k 0)) -
              unitTranspose w μ
                (currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ) y‖ ≤
          C * C𝓛 *
            ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
            ϱ ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_twoLatticeCurrent_bond G hG hGc h hβ hβ₁
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k _ j hj ϱ hϱ S A hA hsize hhol w C𝓛 hw hmass hvar μ y hy
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  have hK : 0 ≤ C * ((ChangeOfBase.grid h m k).spacing 0 /
      (ChangeOfBase.grid h m k).spacing j) ^ β * ϱ ^ 2 :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Scales.spacing_zero_div_nonneg _ j) _))
      (sq_nonneg ϱ)
  -- Step 4: the transpose is a combination with real weights of the sum one
  have e : unitTranspose w μ
      (currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ) y =
      ∑ b, (((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * w μ b y : ℝ) : ℂ) •
        currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ b := by
    rw [unitTranspose_apply, smul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul, ← Complex.coe_smul]
  have hsum : ∑ b, (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * w μ b y = 1 := by
    rw [← mul_sum, hmass, inv_mul_cancel₀ hL.ne']
  have key := Finset.norm_sum_smul_sub_le_of_sum_eq_one (𝕜 := ℂ) hsum
    (f := fun b ↦ currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ b)
    (v := currentRemainder ((ChangeOfBase.grid h m k).spacing 0 : ℂ) hG 1
      (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) μ
      (y.cast (nn_succ_succ h m k 0)))
    (K := C * ((ChangeOfBase.grid h m k).spacing 0 /
      (ChangeOfBase.grid h m k).spacing j) ^ β * ϱ ^ 2 / (ChangeOfBase.grid h m k).spacing j ^ 3)
    fun b _ hb ↦ by
      have hb' : w μ b y ≠ 0 := right_ne_zero_of_mul hb
      rw [norm_sub_rev, le_div_iff₀ (by positivity), mul_comm]
      exact H j hj ϱ hϱ S A hA hsize hhol y hy b (hw μ b y hb') μ
  rw [e, norm_sub_rev]
  have hvar' : ∑ b, |(((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * w μ b y| ≤ C𝓛 := by
    simp_rw [abs_mul, abs_inv, abs_of_pos hL, ← mul_sum]
    rw [inv_mul_le_iff₀ hL, mul_comm]
    exact hvar μ y
  set K := C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
    ϱ ^ 2
  calc _ ≤ (ChangeOfBase.grid h m k).spacing j ^ 3 * ((∑ b, |(((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
        w μ b y|) * (K / (ChangeOfBase.grid h m k).spacing j ^ 3)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (∑ b, |(((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * w μ b y|) * K := by field_simp
    _ ≤ C𝓛 * K := mul_le_mul_of_nonneg_right hvar' hK
    _ = _ := by ring

/-! ### The lemma -/

/-- **Supplement `S-lem:two-lattice-current`**, at the trivial gauge field `U^B = 1`: there are
`c ∈ (0, 1]` and `C ≥ 0`, depending on `L`, `G` and `β` only, such that for `j ≥ 1`, a set `S` of
sites of `T^{(0)}` and a form `𝐀` on `T^{(-1)}` with values in `𝔤^c` whose three numbers at the
scale `a_j` on `S⁺` are at most `ϱ ≤ c`, at the bonds of `T^{(0)}` which begin within the distance
`3a₀` of `S` and at the sites there, the Hölder quotients being formed on `S⁺` and on these sites
(over the pairs whose box of cells lies in the set, the convention of Supplement
`def:regular-families` and Core `def:local-divergence-form`; see the module docstring):
* (i) `a_j ‖r₁(𝐀)‖, a_j² ‖∇r₁(𝐀)‖ ≤ C (a₀/a_j) ϱ²` and
  `a_j² ‖∇r₁(𝐀)‖^{(j)}_β ≤ C (a₀/a_j)^{1-β} ϱ²`;
* (ii) the three numbers of `Q₁𝐀` are at most `ϱ`, and those of `Y(𝐀) = Q₁𝐀 + r₁(𝐀)` at most
  `(1 + Cϱ)ϱ`, `Cϱ ≤ 1`;
* (iii) for the transpose `𝓛ᵀ` of every lift with real weights as in
  `exists_twoLatticeCurrent_current`, `a_j³ ‖𝐅^A(1, Y(𝐀))(c) - (𝓛ᵀ𝐅^B(1, 𝐀))(c)‖ ≤
  C C_𝓛 (a₀/a_j)^β ϱ²` at the bonds `c` of `T^{(0)}` which begin in `S`. -/
theorem exists_twoLatticeCurrent (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ), 1 ≤ j → ∀ ϱ : ℝ, ϱ ≤ c →
      ∀ (S : Finset (Site (nn h m (k + 1) 1))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 (liftNbhd S (6 * (2 * h + 1))) (j + 1) ϱ A →
      HolderBoundOn 1 (liftNbhd S (6 * (2 * h + 1))) (liftNbhd S (6 * (2 * h + 1)))
        ((2 * h + 1) ^ (j + 1)) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
        (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
        (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β →
      (IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j
          (C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
            ϱ ^ 2)
          (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) ∧
        HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
          (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
          (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
            (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A))
          (C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^
            (1 - β) * ϱ ^ 2 / (ChangeOfBase.grid h m k).spacing j ^ 2) β) ∧
      (IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j ϱ
          (firstQ 1 A) ∧
        HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
          (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
          (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 (firstQ 1 A))
          (ϱ / (ChangeOfBase.grid h m k).spacing j ^ 2) β) ∧
      (C * ϱ ≤ 1 ∧
        IsFieldOfSizeOn (ChangeOfBase.grid h m k) 1 (runANbhd S 5) (runANbhd S 3) j
          ((1 + C * ϱ) * ϱ)
          (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) ∧
        HolderBoundOn 1 (runANbhd S 3) (runANbhd S 3) ((2 * h + 1) ^ j)
          (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
          (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1
            (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A))
          ((1 + C * ϱ) * ϱ / (ChangeOfBase.grid h m k).spacing j ^ 2) β) ∧
      ∀ (w : Fin 4 → Site (nn h m (k + 1) 0) → Site (nn h m (k + 1) 1) → ℝ) (C𝓛 : ℝ),
      (∀ μ b y, w μ b y ≠ 0 → dinf b (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) →
      (∀ μ y, ∑ b, w μ b y = ((2 * h + 1 : ℕ) : ℝ) ^ 4) →
      (∀ μ y, ∑ b, |w μ b y| ≤ C𝓛 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) →
      ∀ μ : Fin 4, ∀ y ∈ S,
        (ChangeOfBase.grid h m k).spacing j ^ 3 *
            ‖currentRemainder ((ChangeOfBase.grid h m k).spacing 0 : ℂ) hG 1
                (firstMovedField 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A) μ
                (y.cast (nn_succ_succ h m k 0)) -
              unitTranspose w μ
                (currentRemainder ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) hG 1 A μ) y‖ ≤
          C * C𝓛 *
            ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) ^ β *
            ϱ ^ 2 := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_twoLatticeCurrent_remainder G hGc h hβ
  obtain ⟨c₂, C₂, hc₂, hC₂, -, H₂⟩ := exists_twoLatticeCurrent_movedField G hGc h hβ hβ₁
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := exists_twoLatticeCurrent_current G hG hGc h hβ hβ₁
  have hC₁C : C₁ ≤ max (max C₁ C₂) C₃ := le_max_of_le_left (le_max_left _ _)
  have hC₂C : C₂ ≤ max (max C₁ C₂) C₃ := le_max_of_le_left (le_max_right _ _)
  have hC₃C : C₃ ≤ max (max C₁ C₂) C₃ := le_max_right _ _
  have hC : 0 ≤ max (max C₁ C₂) C₃ := hC₃.trans hC₃C
  refine ⟨min (min c₁ c₂) (min c₃ (1 / (max (max C₁ C₂) C₃ + 1))), max (max C₁ C₂) C₃,
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ (div_pos one_pos (by linarith))),
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((div_le_one (by linarith)).2 (by linarith))), hC, ?_⟩
  intro m k _ j hj ϱ hϱ S A hA hsize hhol
  have hϱ₁ : ϱ ≤ c₁ := hϱ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϱ₂ : ϱ ≤ c₂ := hϱ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hϱ₃ : ϱ ≤ c₃ := hϱ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱC : ϱ ≤ 1 / (max (max C₁ C₂) C₃ + 1) :=
    hϱ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hr, hrh, -⟩ := H₁ j hj ϱ hϱ₁ S A hA hsize
  obtain ⟨hY, hYh, -⟩ := H₂ j hj ϱ hϱ₂ S A hA hsize
  have hq₀ := (ChangeOfBase.grid h m k).spacing_zero_div_nonneg j
  have ht := (ChangeOfBase.grid h m k).spacing_pos j
  have hYρ : (1 + C₂ * ϱ) * ϱ ≤ (1 + max (max C₁ C₂) C₃ * ϱ) * ϱ := by
    nlinarith [mul_le_mul_of_nonneg_right hC₂C (sq_nonneg ϱ)]
  have hQh := holderBoundOn_firstQ_one hhol
  rw [(ChangeOfBase.isShift_grid h m k).spacing_succ] at hQh
  refine ⟨⟨hr.mono_const ?_, hrh.mono_const ?_⟩, ⟨isFieldOfSizeOn_firstQ_one hsize, hQh⟩,
    ⟨?_, hY.mono_const hYρ,
      (hYh hhol).mono_const (div_le_div_of_nonneg_right hYρ (by positivity))⟩,
    fun w C𝓛 hw hmass hvar μ y hy ↦
      (H₃ j hj ϱ hϱ₃ S A hA hsize hhol w C𝓛 hw hmass hvar μ y hy).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C hq₀) (sq_nonneg ϱ)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C
      (Real.rpow_nonneg hq₀ _)) (sq_nonneg ϱ)) (by positivity)
  · rcases le_total ϱ 0 with h₀ | h₀
    · exact (mul_nonpos_of_nonneg_of_nonpos hC h₀).trans zero_le_one
    · calc _ ≤ max (max C₁ C₂) C₃ * (1 / (max (max C₁ C₂) C₃ + 1)) :=
            mul_le_mul_of_nonneg_left hϱC hC
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  · have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
    have hC𝓛 : 0 ≤ C𝓛 := (mul_nonneg_iff_of_pos_right hL).1
      ((sum_nonneg fun b _ ↦ abs_nonneg (w μ b y)).trans (hvar μ y))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₃C hC𝓛) (Real.rpow_nonneg hq₀ _)) (sq_nonneg ϱ)

end CoreLean.WilsonLoop
