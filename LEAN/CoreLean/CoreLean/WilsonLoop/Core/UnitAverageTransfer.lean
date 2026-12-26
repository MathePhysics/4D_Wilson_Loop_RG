module

public import CoreLean.RelativeAverageTransfer
public import CoreLean.WilsonLoop.Core.UnitAverage
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Factor

/-!
# The average and `q_c` are one function for all positions and all tori

Core `lem:average`(ii), `prop:relative-average`(viii) ("One function for all scales"),
`lem:unit-average-bond`: the average `M(U)(c)` at the bond `c = (y, y + L e_μ)` reads the
configuration only on the positive bonds of the integer box `[-h, 3h + 1]⁴` from `y`, `L = 2h + 1`
(`RelativeAverage.InR`), and it is the same function of these values at every position and on
every torus.  Upstream proves this for the average with the logarithm series
(`RelativeAverage.avgM_agree`); here it is proved for the average with any domain and logarithm
(`RelativeAverage.avgG_eq_of_forall_inR`), so for the average `Config.blockAverage` of
`def:average` (`Config.blockAverage_eq_of_forall_inR`), and it passes to the left side of
`eq:unit-average` (`unitAvgLog_eq_of_agree`), to its linear part `Q̃`
(`unitQ_apply_eq_of_forall_inR`) and to `q_c` (`unitQc_eq_of_forall_inR`): on two tori `T^{(n)}` of
at least two blocks per side, `Q̃` at two bonds in the same direction is one function of the forms
on their boxes when the configurations agree there, and so are the maps `q_c`.

The derivative is transferred by the restriction to the box read on the other torus
(`RelativeAverage.boxTransport`), through which the two functions factor
(`RelativeAverage.fderiv_eq_comp_boxTransport_of_agree`, from `fderiv_eq_comp_of_factors`).

## Main definitions

* `RelativeAverage.offsetForm h y'`: the form of a torus with given values at the integer offsets of
  the box of `y'`, and `0` off the box.
* `RelativeAverage.boxTransport h y y'`: the form of `T'` with the values of a form of `T` on the
  box of `y`, read from `y'`, and `0` off the box; on upstream's reference torus it is `refForm`
  (`RelativeAverage.refForm_eq_boxTransport`).

## Main statements

* `RelativeAverage.fderiv_eq_comp_boxTransport_of_agree`: a function of the data on a box has its
  derivative read through the transport.
* `RelativeAverage.avgG_eq_of_forall_inR`: the average with any domain and logarithm is one
  function of the configuration on the box.
* `Config.blockAverage_eq_of_forall_inR`, `unitAvgLog_eq_of_agree`: the same for the average of
  `def:average` and for the left side of `eq:unit-average`.
* `unitQ_apply_eq_of_forall_inR`: **`Q̃` is one function of the configuration and the form on the
  box of a bond**.
* `unitQ_apply_eq_of_agree` gives equality of the linearised averages for configurations and
  forms agreeing on the two boxes.
* `unitQc_eq_of_forall_inR`: **`q_c` is one function of the configuration on the box of `c`**.

## References

* Core (`BALABAN_CORE.tex`) `lem:average`(ii), `prop:relative-average`(viii),
  `def:unit-average`, `lem:unit-average-bond`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open LatticePaths AverageHolo BlockPaths AxialReference

variable {n n' h : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {B : Form1 N n} {y : Site n}
  {V' : Config N n'} {B' : Form1 N n'} {y' : Site n'}

instance InR.decidablePred (h : ℕ) : DecidablePred (InR h) := fun _ ↦ by
  unfold InR; infer_instance

/-! ### The average -/

/-- **The average with any domain and logarithm is one function of the configuration on the box**
(Core `lem:average`(ii), `prop:relative-average`(viii)): if two configurations of two tori agree
on the positive bonds of the boxes `[-h, 3h + 1]⁴` from `y` and `y'` (`InR`), their averages with
the domain `inN` and the logarithm `log` at the bonds `(y, y + (2h + 1) e_μ)` and
`(y', y' + (2h + 1) e_μ)` are equal: the loops and the straight paths of the average run in the
box (`ilpath_inR`, `segc_inR`).  Upstream's `avgM_agree` is the case of the logarithm series.

The box `[-h, 3h + 1]⁴` is larger than the region `B¹(c)` of `lem:average`(ii), the bonds with both
ends in the two blocks `B(c₋) ∪ B(c₊)` (`[-h, h]⁴` and its translate by `(2h + 1) e_μ`), on which
`AverageHolo.avgG_congr` states the locality on one torus: the statement on two tori with the
sharp region needs the integer paths of the average with both ends of each bond in the blocks. -/
theorem avgG_eq_of_forall_inR (inN : GLN → Prop) (log : GLN → Mat) (μ : Fin 4)
    (hV : ∀ v, InR h v → ∀ ν, V ν (ofs y v) = V' ν (ofs y' v)) :
    avgG inN log V y μ h (2 * h + 1 : ℕ) = avgG inN log V' y' μ h (2 * h + 1 : ℕ) := by
  have hA : Agree h V 0 y V' 0 y' := fun v hv ν ↦ ⟨hV v hv ν, rfl⟩
  have hl (x : Pts h) (Γ Γ' : Ords (offP h x)) :
      V.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ') =
        V'.hol (lpathZ y' μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ') := by
    change V.hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') =
      V'.hol (lpath y' μ (2 * h + 1) (offP h) (ordG h) x Γ Γ')
    rw [lpath_map, lpath_map, hol_map, hol_map]
    exact (holI_agree hA _ (ilpath_inR μ h x Γ Γ')).1
  have hs : V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) = V'.hol (segZ μ y' ((2 * h + 1 : ℕ) : ℤ)) := by
    have e := segZ_map y μ 0 ((2 * h + 1 : ℕ) : ℤ)
    have e' := segZ_map y' μ 0 ((2 * h + 1 : ℕ) : ℤ)
    rw [ofs_zero] at e e'
    rw [e, e', hol_map, hol_map]
    exact (holI_agree hA _ (segc_inR μ h)).1
  exact Average.avg_congr_of_loop_eq (fun x Γ Γ' ↦ by rw [loop_eq_holZ, loop_eq_holZ, hl]) hs

omit [NeZero n] [NeZero n'] in
/-- **The moved configurations agree on the box** where the configurations and the forms do. -/
theorem forall_inR_moveC (hA : Agree h V B y V' B' y') (v : Fin 4 → ℤ) (hv : InR h v)
    (ν : Fin 4) : moveC V B ν (ofs y v) = moveC V' B' ν (ofs y' v) := by
  simp only [moveC, (hA v hv ν).1, (hA v hv ν).2]

/-! ### The transport of a form to the box of another torus -/

/-- **The form with given values at the integer offsets of a box**: the form of `T'` whose value at
the bond `(ν, y' + v)` of the box `[-h, 3h + 1]⁴` from `y'` (`InR`) is `F(ν, v)`, and `0` off the
box; `v` is the representative of the site in the box (`AxialReference.rep`). -/
def offsetForm (h : ℕ) (y' : Site n') : (Fin 4 × (Fin 4 → ℤ) → Mat) →ₗ[ℂ] Form1 N n' where
  toFun F ν z := if InR h (rep y' h z) then F (ν, rep y' h z) else 0
  map_add' F F' := funext₂ fun ν z ↦ by by_cases hz : InR h (rep y' h z) <;> simp [hz]
  map_smul' a F := funext₂ fun ν z ↦ by by_cases hz : InR h (rep y' h z) <;> simp [hz]

omit [NeZero n'] in
theorem offsetForm_apply (F : Fin 4 × (Fin 4 → ℤ) → Mat) (ν : Fin 4) (z : Site n') :
    offsetForm h y' F ν z = if InR h (rep y' h z) then F (ν, rep y' h z) else 0 :=
  rfl

omit [NeZero n'] in
/-- **The form with given values in the box reads the box only.** -/
theorem dependsOn_offsetForm (h : ℕ) (y' : Site n') :
    DependsOn (offsetForm (N := N) h y') {b | InR h b.2} := fun F F' hF ↦ funext₂ fun ν z ↦ by
  rw [offsetForm_apply, offsetForm_apply]
  split_ifs with hz
  · exact hF (ν, rep y' h z) hz
  · rfl

omit [NeZero n'] in
/-- **A linear function of the form with given values in the box reads the box only**: the
formulas of the operators read on a reference torus (`unitQOneFormula`, `unitTransportOneFormula`)
are of this shape. -/
theorem dependsOn_comp_offsetForm {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : Form1 N n' →ₗ[ℂ] M) (h : ℕ) (y' : Site n') :
    DependsOn (T ∘ₗ offsetForm h y') {b | InR h b.2} :=
  fun _ _ hF ↦ congrArg T (dependsOn_offsetForm h y' hF)

/-- **The offset `h e_μ` lies in the box `[-h, 3h + 1]⁴`**: for `L = 2h + 1` it is the offset of
the central bond of a bond `c` in the direction `μ` from `L c₋`
(`WilsonLoop.unitCentralBond_snd_add_nsmul`). -/
theorem inR_single (h : ℕ) (μ : Fin 4) : InR h (Pi.single μ (h : ℤ)) := fun σ ↦ by
  by_cases hσ : σ = μ
  · subst hσ
    simp only [Pi.single_eq_same]
    omega
  · simp only [Pi.single_eq_of_ne hσ]
    omega

/-- **The transport of the forms to the box of another torus**: the form of `T'` whose value at
the bond `(ν, y' + v)` of the box `[-h, 3h + 1]⁴` from `y'` (`InR`) is the value of `B` at
`(ν, y + v)`, and `0` off the box (`offsetForm`). -/
def boxTransport (h : ℕ) (y : Site n) (y' : Site n') :
    Form1 N n →L[ℂ] Form1 N n' :=
  LinearMap.toContinuousLinearMap <| offsetForm h y' ∘ₗ
    { toFun := fun B b ↦ B b.1 (ofs y b.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

omit [NeZero n'] in
theorem boxTransport_apply (B : Form1 N n) (ν : Fin 4) (z : Site n') :
    boxTransport h y y' B ν z = if InR h (rep y' h z) then B ν (ofs y (rep y' h z)) else 0 :=
  rfl

omit [NeZero n'] in
/-- **The transport is the form with the values of `B` at the offsets from `y`**
(`offsetForm`). -/
theorem boxTransport_eq_offsetForm (B : Form1 N n) :
    boxTransport h y y' B = offsetForm h y' fun b ↦ B b.1 (ofs y b.2) :=
  rfl

/-- **Two forms which agree on their boxes have the same transport** to a third torus. -/
theorem boxTransport_eq_of_agree {n'' : ℕ} {y'' : Site n''} {V : Config N n} {V' : Config N n'}
    {B : Form1 N n} {B' : Form1 N n'} (h' : Agree h V B y V' B' y') :
    boxTransport h y y'' B = boxTransport h y' y'' B' := by
  funext ν x
  rw [boxTransport_apply, boxTransport_apply]
  split
  · exact (h' _ ‹_› ν).2
  · rfl

/-- The offsets of the box are the representatives of its points on a torus of side at least
`4h + 2`. -/
theorem rep_ofs_of_inR (hn : 4 * h + 2 ≤ n) {v : Fin 4 → ℤ} (hv : InR h v) :
    rep y h (ofs y v) = v :=
  rep_ofs y h fun σ ↦ ⟨(hv σ).1, (hv σ).2.trans (by
    have : (4 * h + 2 : ℤ) ≤ n := by exact_mod_cast hn
    omega)⟩

/-- On the box from `y'`, the transport reads the form on the box from `y`. -/
theorem boxTransport_apply_ofs (hn' : 4 * h + 2 ≤ n') (B : Form1 N n) {v : Fin 4 → ℤ}
    (hv : InR h v) (ν : Fin 4) : boxTransport h y y' B ν (ofs y' v) = B ν (ofs y v) := by
  rw [boxTransport_apply, rep_ofs_of_inR hn' hv, ite_eq_left_of_eq_true _ _ (eq_true hv)]

/-- **A form and its transport agree on the boxes** (`Agree`), with configurations which agree
there. -/
theorem agree_boxTransport (hn' : 4 * h + 2 ≤ n')
    (hV : ∀ v, InR h v → ∀ ν, V ν (ofs y v) = V' ν (ofs y' v)) (B : Form1 N n) :
    Agree h V B y V' (boxTransport h y y' B) y' := fun v hv ν ↦
  ⟨hV v hv ν, (boxTransport_apply_ofs hn' B hv ν).symm⟩

omit [NeZero n] [NeZero n'] in
/-- The agreement of the data on two boxes is symmetric. -/
theorem Agree.symm (hA : Agree h V B y V' B' y') : Agree h V' B' y' V B y := fun v hv ν ↦
  ⟨(hA v hv ν).1.symm, (hA v hv ν).2.symm⟩

/-- **A function of the data on a box has its derivative read through the transport** (Core
`prop:relative-average`(viii), "One function for all scales"): on two tori of side at least
`4h + 2`, with configurations which agree on the boxes from `y` and `y'`, if `f` and `f'` take the
same value at any two forms which agree there (`Agree`), then the derivative of `f` at `0` is that
of `f'` after the transport of the forms to the box of `y'` (`boxTransport`): `f` and `f'` factor
through each other by the transports (`agree_boxTransport`, `fderiv_eq_comp_of_factors`). -/
theorem fderiv_eq_comp_boxTransport_of_agree {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hn : 4 * h + 2 ≤ n) (hn' : 4 * h + 2 ≤ n')
    (hV : ∀ v, InR h v → ∀ ν, V ν (ofs y v) = V' ν (ofs y' v)) {f : Form1 N n → E}
    {f' : Form1 N n' → E} (hf : ∀ C C', Agree h V C y V' C' y' → f C = f' C') :
    fderiv ℂ f 0 = (fderiv ℂ f' 0).comp (boxTransport h y y') :=
  fderiv_eq_comp_of_factors _ (boxTransport h y' y)
    (fun C ↦ hf _ _ (agree_boxTransport hn' hV C))
    fun C' ↦ (hf _ _ (agree_boxTransport hn (fun v hv ν ↦ (hV v hv ν).symm) C').symm).symm

/-- **The transport of a form carried by a bond of the box** is the form with the same value at
the bond of the other box. -/
theorem boxTransport_single (hn : 4 * h + 2 ≤ n) (hn' : 4 * h + 2 ≤ n') {v : Fin 4 → ℤ}
    (hv : InR h v) (μ : Fin 4) (Z : Mat) :
    boxTransport h y y' (Form1.single (μ, ofs y v) Z) = Form1.single (μ, ofs y' v) Z := by
  funext ν z
  rw [boxTransport_apply, Form1.single_apply, Form1.single_apply]
  have hz : ofs y' (rep y' h z) = z := StraightExtension.ofs_rep y' h z
  by_cases hw : InR h (rep y' h z)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
    refine if_congr ⟨fun he ↦ ?_, fun he ↦ ?_⟩ rfl rfl <;> obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    · rw [← rep_ofs_of_inR (y := y) hn hw, he', rep_ofs_of_inR hn hv] at hz
      rw [← hz]
    · rw [he', rep_ofs_of_inR hn' hv]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hw, ite_eq_right_iff.2 fun he ↦ absurd ?_ hw]
    rw [(Prod.mk.inj he).2, rep_ofs_of_inR hn' hv]
    exact hv

omit [NeZero n'] in
/-- **Upstream's form of the reference torus is the transport to its box**: the reference torus
`(ℤ/(4h + 2))^4` of `relAvg_reference` is the box `[-h, 3h + 1]⁴` from `0`, so the transport of a
form to the box from `0` (`boxTransport`) is upstream's `refForm`. -/
theorem refForm_eq_boxTransport (B : Form1 N n) (y : Site n) :
    refForm h B y = boxTransport h y (0 : Site (4 * h + 2)) B := by
  funext ν z
  have hz : InR h (rep 0 h z) := fun σ ↦ ⟨(rep_range 0 h z σ).1, (rep_range 0 h z σ).2.trans (by
    push_cast; omega)⟩
  rw [boxTransport_apply, ite_eq_left_of_eq_true _ _ (eq_true hz)]
  rfl

end RelativeAverage

open LatticePaths AverageHolo RelativeAverage

variable {m m' L : ℕ} [NeZero (L * m)] [NeZero (L * m')] {r : ℝ}

/-! ### The average of `def:average` and the left side of `eq:unit-average` -/

/-- **The average is one function of the configuration on the box** (Core `lem:average`(ii),
`prop:relative-average`(viii)): for odd `L`, if two configurations of two tori agree on the
positive bonds of the boxes `[-L/2, 3L/2]⁴` from the images `L y`, `L y'` of two sites of the block
lattices (`RelativeAverage.InR`), their averages at the bonds of `y` and `y'` in the direction `μ`
are equal (`RelativeAverage.avgG_eq_of_forall_inR`). -/
theorem Config.blockAverage_eq_of_forall_inR (hL : Odd L) {U : Config N (L * m)}
    {U' : Config N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'}
    (hU : ∀ v, InR (L / 2) v → ∀ ν,
      U ν (ofs (WilsonLoop.scaleSite L y) v) = U' ν (ofs (WilsonLoop.scaleSite L y') v)) :
    U.blockAverage r L μ y = U'.blockAverage r L μ y' := by
  have e := avgG_eq_of_forall_inR (Average.InBall r) Average.logU μ hU
  rw [Nat.two_mul_div_two_add_one_of_odd hL] at e
  exact e

namespace WilsonLoop

/-- **The left side of `eq:unit-average` is one function of the data on the box** (Core
`lem:average`(ii), `prop:relative-average`(viii)): for odd `L`, if the configurations and the
forms agree on the boxes from the images `L y`, `L y'` of two sites of the block lattices
(`RelativeAverage.Agree`), the left sides of `eq:unit-average` at the bonds of `y` and `y'` in the
direction `μ` are equal (`Config.blockAverage_eq_of_forall_inR`). -/
theorem unitAvgLog_eq_of_agree (hL : Odd L) {V : Config N (L * m)} {B : Form1 N (L * m)}
    {V' : Config N (L * m')} {B' : Form1 N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'}
    (hA : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) :
    unitAvgLog r L V B μ y = unitAvgLog r L V' B' μ y' := by
  unfold unitAvgLog
  rw [Config.blockAverage_eq_of_forall_inR hL μ (forall_inR_moveC hA),
    Config.blockAverage_eq_of_forall_inR hL μ fun v hv ν ↦ (hA v hv ν).1]

/-- **`Q̃` is one function of the configuration and the form on the box of a bond** (Core
`def:unit-average`(i), `prop:relative-average`(viii)): for odd `L`, on two tori of at least two
blocks per side, if two configurations agree on the positive bonds of the boxes `[-L/2, 3L/2]⁴`
from the images `L y`, `L y'` of two sites of the block lattices (`RelativeAverage.InR`), then
`(Q̃ B)(μ, y)` is `(Q̃' B')(μ, y')` at the transport `B'` of `B` to the box of `y'`
(`RelativeAverage.boxTransport`).  The left sides of `eq:unit-average` at the two bonds factor
through each other by the transports between the boxes (`unitAvgLog_eq_of_agree`), so their
derivatives do (`RelativeAverage.fderiv_eq_comp_boxTransport_of_agree`). -/
theorem unitQ_apply_eq_of_forall_inR (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {V : Config N (L * m)} {V' : Config N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'}
    (hV : ∀ v, InR (L / 2) v → ∀ ν,
      V ν (ofs (scaleSite L y) v) = V' ν (ofs (scaleSite L y') v)) (B : Form1 N (L * m)) :
    unitQ r L V B μ y =
      unitQ r L V' (boxTransport (L / 2) (scaleSite L y) (scaleSite L y') B) μ y' := by
  rw [unitQ_apply, unitQ_apply, fderiv_eq_comp_boxTransport_of_agree
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm)
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm') hV
    (f := fun B ↦ unitAvgLog r L V B μ y) (f' := fun B ↦ unitAvgLog r L V' B μ y')
    fun _ _ ↦ unitAvgLog_eq_of_agree hL μ, ContinuousLinearMap.comp_apply]

/-- **Agreement of the plain linearised averages** (Core `def:unit-average`(i)).
Transfer both forms to the second box, where the two transports agree pointwise. -/
theorem unitQ_apply_eq_of_agree {L m m' : ℕ} [NeZero (L * m)] [NeZero (L * m')] {r : ℝ}
    {V : Config N (L * m)} {V' : Config N (L * m')} {B : Form1 N (L * m)}
    {B' : Form1 N (L * m')} (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (μ : Fin 4) {y : Site m} {y' : Site m'}
    (h : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) :
    unitQ r L V B μ y = unitQ r L V' B' μ y' := by
  rw [unitQ_apply_eq_of_forall_inR hL hm hm' μ (fun v hv ν ↦ (h v hv ν).1),
    unitQ_apply_eq_of_forall_inR hL hm' hm' μ (V' := V') (y' := y') (fun _ _ _ ↦ rfl) B']
  exact congrArg (fun X ↦ unitQ r L V' X μ y') (boxTransport_eq_of_agree h)

/-- **`q_c` is one function of the configuration on the box of `c`** (Core
`lem:unit-average-bond`, `prop:relative-average`(viii)): for odd `L`, on two tori of at least two
blocks per side, if two configurations agree on the positive bonds of the boxes `[-L/2, 3L/2]⁴`
from the images `L y`, `L y'` of the first ends of two bonds `c`, `c'` in the same direction
(`RelativeAverage.InR`), then `q_c = q_{c'}`: `Q̃` is one function of the forms on the boxes
(`unitQ_apply_eq_of_forall_inR`), and the transport maps the form carried by the central bond of `c`
to that carried by the central bond of `c'` (`RelativeAverage.boxTransport_single`). -/
theorem unitQc_eq_of_forall_inR (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m') {V : Config N (L * m)}
    {V' : Config N (L * m')} {c : Fin 4 × Site m} {c' : Fin 4 × Site m'} (hc : c.1 = c'.1)
    (hV : ∀ v, InR (L / 2) v → ∀ ν,
      V ν (ofs (scaleSite L c.2) v) = V' ν (ofs (scaleSite L c'.2) v)) :
    unitQc r L V c = unitQc r L V' c' := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨μ', y'⟩ := c'
  obtain rfl : μ = μ' := hc
  have hn := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm
  have hn' := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm'
  have hb {k : ℕ} [NeZero (L * k)] (x : Site k) :
      unitCentralBond L (μ, x) = (μ, ofs (scaleSite L x) (Pi.single μ ((L / 2 : ℕ) : ℤ))) := by
    have e := unitCentralBond_snd_add_nsmul (L := L) (μ, x) 0
    rw [zero_smul, add_zero, add_zero] at e
    exact Prod.ext rfl e
  ext1 Z
  rw [unitQc_apply, unitQc_apply, unitQ_apply_eq_of_forall_inR hL hm hm' μ hV, hb, hb,
    boxTransport_single hn hn' (inR_single _ μ)]

end WilsonLoop

end CoreLean
