module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.StraightLiftConfig
import CoreLean.WilsonLoop.Core.PlaquetteBound
import CoreLean.WilsonLoop.Core.StraightLiftLocality

/-!
# The transposed lift at gauge fields near the trivial configuration around one site

The value of the transposed lift at a coarse bond reads the gauge field only near the first end
of this bond. So the comparison of the transposed lifts at two gauge fields near `1`, and the
comparison with the trivial configuration, need the smallness of the gauge fields on the bonds
near this site only. This is the form in which the estimates apply in a local gauge: such a gauge
makes the gauge field small in a box, not on the torus.

## Main statements

* `IsNearOnePair.restrictOn`: two gauge fields which are near `1` and near each other on the bonds
  in a set of sites, continued by `1`.
* `exists_norm_straightLiftT_sub_le_on_box`: the transposed lifts at two such gauge fields.
* `exists_norm_straightLiftT_sub_const_le_on_box`: the transposed lift of a form which is nearly
  constant near the bond.
* `straightLiftT_gauge_of_near`: the covariance of the transposed lift at a bond, for a gauge in
  which the links around this bond are near `1`.

## Implementation notes

The gauge fields are cut off by `Config.restrictOn`, the global estimates are applied to the
cut-off fields, and `straightLiftT_congr_config` takes the values back. Nothing is assumed about
the gauge fields at the other bonds, where they need not be unitary. The constants are those
of the global estimates.

## References

Supplement `lem:change-of-base`(iii) (the local gauge, the operators, the form `p_Δ`),
`lem:form-lift`(ii), (iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MultiscaleAverages

open LatticePaths LatticeKappa ConcretePairing Blocks
open BlockHolonomies RelativeAverage Transports WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two gauge fields near `1` on the bonds in `X`, continued by `1`** (Supplement
`lem:change-of-base`(iii), the local gauge): the bounds on the bonds in `X` become bounds on the
torus. -/
theorem IsNearOnePair.restrictOn {n : ℕ} [NeZero n] {X : Finset (Site n)} {W W' : Config N n}
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hW : ∀ b ∈ bondsIn X, IsU (W b.1 b.2) ∧ IsU (W' b.1 b.2) ∧
      ‖(W b.1 b.2 : Mat) - 1‖ ≤ a ∧ ‖(W' b.1 b.2 : Mat) - 1‖ ≤ a ∧
      ‖(W b.1 b.2 : Mat) - W' b.1 b.2‖ ≤ ε) :
    IsNearOnePair (W.restrictOn X) (W'.restrictOn X) a ε := by
  have key (ν z) : IsU (W.restrictOn X ν z) ∧ IsU (W'.restrictOn X ν z) ∧
      ‖(W.restrictOn X ν z : Mat) - 1‖ ≤ a ∧ ‖(W'.restrictOn X ν z : Mat) - 1‖ ≤ a ∧
      ‖(W.restrictOn X ν z : Mat) - W'.restrictOn X ν z‖ ≤ ε := by
    by_cases hb : (ν, z) ∈ bondsIn X
    · simpa only [W.eqOnBondsIn_restrictOn X _ hb, W'.eqOnBondsIn_restrictOn X _ hb] using hW _ hb
    · simpa [Config.restrictOn, hb, ha, hε] using IsU.one
  exact
    { gauge := fun ν z ↦ (key ν z).1
      gauge' := fun ν z ↦ (key ν z).2.1
      near := fun ν z ↦ (key ν z).2.2.1
      near' := fun ν z ↦ (key ν z).2.2.2.1
      sub_le := fun ν z ↦ (key ν z).2.2.2.2 }

/-- **The transposed lifts at two gauge fields near `1` around one site** (Supplement
`lem:change-of-base`(iii), the operators in the local gauge): `exists_norm_straightLiftT_sub_le`,
with the hypotheses on the gauge fields only on the bonds within `5L` of the first end of the
coarse bond, for every cut `D`. -/
theorem exists_norm_straightLiftT_sub_le_on_box (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {D : Site (nn h m k (j + 1)) → Prop} {W W' : Config N (nn h m k j)}
        (y : Site (nn h m k (j + 1))) {a ε : ℝ},
      0 ≤ a → a ≤ c → 0 ≤ ε →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (W b.1 b.2) ∧ IsU (W' b.1 b.2) ∧
        ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧
        ‖(W' b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧
        ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - W' b.1 b.2‖ ≤ ε) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x‖ ≤ M) →
      ∀ μ, ‖straightLiftT W hj D g μ y‖ ≤ K * M ∧
        ‖straightLiftT W hj D g μ y - straightLiftT W' hj D g μ y‖ ≤ K * ε * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le N h
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn D W W' y a ε ha hac hε hW g M hM hg μ
  rw [← straightLiftT_congr_config hj hn y (W.eqOnBondsIn_restrictOn _) μ,
    ← straightLiftT_congr_config hj hn y (W'.eqOnBondsIn_restrictOn _) μ]
  exact H hj hn (.restrictOn ha hε hW) hac μ y hM hg

/-- **The transposed lift of a nearly constant form, at a gauge field near `1` around one site**
(Supplement `lem:change-of-base`(iii), the form `p_Δ` in the local gauge):
`exists_norm_straightLiftT_sub_const_le`, with the hypotheses on the gauge field only on the bonds
within `5L` of the first end of the coarse bond. -/
theorem exists_norm_straightLiftT_sub_const_le_on_box (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (W b.1 b.2) ∧ ‖(W b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      ∀ {g : Form1 N (nn h m k j)} {Z : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {η M : ℝ},
      0 ≤ η → (∀ κ, ‖Z κ‖ ≤ M) →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x - Z κ‖ ≤ η) →
      ∀ μ, ‖straightLiftT W hj ⊤ g μ y - Z μ‖ ≤ K * (η + a * M) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_const_le N h
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn W y a ha hac hW g Z η M hη hZ hg μ
  have hpair : IsNearOnePair (W.restrictOn _) (W.restrictOn _) a 0 :=
    .restrictOn ha le_rfl fun b hb ↦
      ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩
  rw [← straightLiftT_congr_config hj hn y (W.eqOnBondsIn_restrictOn _) μ]
  exact H hj hn hpair.gauge hpair.near hac μ y hη hZ hg

/-- The transposed lift on a single bond commutes with a change of gauge when the transformed
links are small on its box, for every cut `D` (Supplement `lem:form-lift`(ii), (iv),
`lem:change-of-base`(iii)). -/
theorem straightLiftT_gauge_of_near [NeZero N] {h m k j : ℕ} (hj : j < k)
    (hn : 4 * h + 4 ≤ nn h m k j) {D : Site (nn h m k (j + 1)) → Prop} {W : Config N (nn h m k j)}
    {u : Site (nn h m k j) → GLN} (hu : ∀ x, IsU (u x))
    (y : Site (nn h m k (j + 1))) {a : ℝ} (ha : 0 ≤ a)
    (hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * a) ≤ 1)
    (hW : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (W.gauge u b.1 b.2) ∧ ‖(W.gauge u b.1 b.2 : Mat) - 1‖ ≤ a)
    (g : Form1 N (nn h m k j)) (μ : Fin 4) :
    straightLiftT (W.gauge u) hj D (AdF1 u g) μ y =
      Ad (u (up h m k j y)) (straightLiftT W hj D g μ y) := by
  let X := siteBox (up h m k j y) (5 * (2 * h + 1))
  let V := (W.gauge u).restrictOn X
  have hpair : IsNearOnePair V V a 0 :=
    .restrictOn ha le_rfl fun b hb ↦
      ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩
  have hp (S : Set (Site (nn h m k j))) : PlaqBoundHS V S (4 * a) := by
    intro κ ν z _
    refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
    have he := norm_hol_sub_hol_le_of_isGaugeField hpair.gauge
      (V' := 1) (fun _ _ ↦ IsU.one) hpair.near (plaqPath κ ν z)
    rw [Config.hol_one] at he
    simpa [plaq, plaqPath] using he
  let v := fun z ↦ (u z)⁻¹
  have he : EqOnBondsIn X (V.gauge v) W := by
    intro b hb
    conv_rhs => rw [← RelativeAverage.gauge_gauge_inv W u]
    exact congrArg (fun g ↦ v b.2 * g * (v (b.2 + unit _ b.1))⁻¹)
      ((W.gauge u).eqOnBondsIn_restrictOn X b hb)
  rw [← straightLiftT_congr_config hj hn y ((W.gauge u).eqOnBondsIn_restrictOn X) μ,
    ← straightLiftT_congr_config hj hn y he μ]
  have hcov := stepTranspose_gauge (((2 * h + 1 : ℕ) : ℂ)⁻¹) (straightLift V hj D)
    (straightLift (V.gauge v) hj D) (v ∘ up h m k j) v
    (straightLift_gauge V hj D v hn (fun z ↦ (hu z).inv) fun _ _ _ ↦
      ⟨goodAt_of_plaqBoundHS hpair.gauge (hp _) hs,
        goodAt_of_plaqBoundHS hpair.gauge (hp _) hs,
        loopsGood_of_plaqBoundHS hpair.gauge (hp _) (by linarith)⟩) (AdF1 u g)
  have hinv : AdF1 v (AdF1 u g) = g := funext fun _ ↦ funext fun _ ↦ Ad_inv_Ad _ _
  rw [hinv] at hcov
  unfold straightLiftT
  rw [hcov, AdF1, Function.comp_apply]
  dsimp only [v]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

end CoreLean.MultiscaleAverages
