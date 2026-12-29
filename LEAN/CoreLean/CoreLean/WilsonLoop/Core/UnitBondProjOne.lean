module

public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.UnitBondGamma
public import CoreLean.WilsonLoop.Core.UnitProjOne

/-!
# The projection `C(1)` on all the bonds is one local formula

Core `def:unit-average`(iii), `def:unit-walks`(iii), at the trivial configuration and with all the
bonds of the block lattice as the set of the coordinates: the complex extension of the projection
`C_ℝ` on all the bonds (`UnitFormData.bondProj`) is given at every bond by one formula of the values
of the form at the integer offsets from a base point of the bond (`bondProjFormula`,
`extend_bondProj_one_apply`): `B(b)`, minus `L³ (L Q̃(1) B)(c)` if `b = b_0(c)` is a central bond
(`unitQOneFormula`).  The base point `L c_-` is `b_- - ⌊L/2⌋ e_σ` for `b = b_0(c)` in the direction
`σ`; it is read so at every bond (`centralFrame`), and the formula depends on the direction of the
bond and on whether it is central.  It reads the box `[-L/2, 3L/2]⁴` only
(`dependsOn_bondProjFormula`), and does not depend on the torus.

## Main definitions

* `centralFrame L b`: the direction of a bond `b` with the information whether it is central, and
  its base point `b_- - ⌊L/2⌋ e_σ`.
* `bondProjFormula hG r L`: the formula of `C(1)`.

## Main statements

* `extend_bondProj_one_apply_unitCentralBond`, `extend_bondProj_apply_of_forall_ne`: the values of
  the complex extension of `C(1)` at the central bonds, and of `C(V)` at the others.
* `extend_bondProj_one_apply`, `dependsOn_bondProjFormula`: `C(1)` is the formula, which reads a
  box only.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-average`(iii), `def:unit-walks`(iii); Supplement
  (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RelativeAverage

variable {N m : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} {L : ℕ}

/-- **The frame of a bond of the fine lattice**: its direction `σ`, whether it is a central bond
`b_0(c)` of the blocks of side `L` (`unitCentralBond`), and the site `b_- - ⌊L/2⌋ e_σ`, which is the
image `L c_-` of the first end of `c` if it is (`centralFrame_unitCentralBond`).

The pair of the direction and of the centrality is the index of the finitely many formulas of
`C(1)` (`bondProjFormula`), and the site is the point from which they read the form: this is the
shape `Y → ι' × Site n` of the pull-back after a stencil in
`eq_funLeft_comp_stencilOp_of_dependsOn`.
The formula of a central bond is centred at `L c_-`; at the other bonds, where any base point would
do, the same expression is used, so that the base point is one affine function of the bond in each
direction, as `exists_hasFibreSymbol_funLeft_comp_stencilOp` asks of the pull-back. -/
def centralFrame (L : ℕ) (b : Fin 4 × Site (L * m)) : (Fin 4 × Prop) × Site (L * m) :=
  ((b.1, ∃ c, unitCentralBond L c = b), b.2 - Pi.single b.1 ((L / 2 : ℕ) : ZMod (L * m)))

/-- **The offset of a bond from the base point of its frame** is `⌊L/2⌋ e_σ`. -/
theorem centralFrame_snd_add (b : Fin 4 × Site (L * m)) :
    ((centralFrame L b).2 + fun σ ↦
      ((Pi.single b.1 ((L / 2 : ℕ) : ℤ) : Fin 4 → ℤ) σ : ZMod (L * m))) = b.2 := by
  funext σ
  by_cases h : σ = b.1
  · subst h
    simp only [centralFrame, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_natCast,
      sub_add_cancel]
  · simp [centralFrame, h]

/-- The frame of the central bond of `c = (σ, y)` is `((σ, true), L y)`
(`unitCentralBond_eq_bZero`). -/
theorem centralFrame_unitCentralBond [NeZero m] (c : Fin 4 × Site m) :
    centralFrame L (unitCentralBond L c) = ((c.1, True), scaleSite L c.2) :=
  Prod.ext (Prod.ext rfl (eq_true ⟨c, rfl⟩)) <| add_right_cancel <|
    (centralFrame_snd_add (unitCentralBond L c)).trans
      (congrArg Prod.snd (unitCentralBond_eq_bZero c))

variable [NeZero L]

variable (r L) in
open Classical in
/-- **The formula of `C(1)` on all the bonds** (Core `def:unit-average`(iii)) in the values of a
`𝔤^c`-valued form at the integer offsets from the base point of a bond `b` in the direction `σ`
(`centralFrame`): the value at `b` itself, of offset `⌊L/2⌋ e_σ`, minus, if `b` is a central bond,
`L³` times the projection to `𝔤^c` of the formula of `L Q̃(1)` (`unitQOneFormula`). -/
def bondProjFormula (i : Fin 4 × Prop) :
    (Fin 4 × (Fin 4 → ℤ) → G.lieCSubmodule hG) →ₗ[ℂ] G.lieCSubmodule hG :=
  LinearMap.proj (i.1, Pi.single i.1 ((L / 2 : ℕ) : ℤ)) -
    if i.2 then (L : ℂ) ^ 3 • ((LinearMap.proj () ∘ₗ projLieC hG Unit) ∘ₗ
      LinearMap.pi fun _ ↦ unitQOneFormula N r L i.1 ∘ₗ valLieC hG (Fin 4 × (Fin 4 → ℤ))) else 0

/-- **The formula at a central bond**: `F(b_0) - L³ (L Q̃(1) F)(c)`, the value of `L Q̃(1)`
projected to `𝔤^c`. -/
theorem coe_bondProjFormula_of_central {i : Fin 4 × Prop} (hi : i.2)
    (F : Fin 4 × (Fin 4 → ℤ) → G.lieCSubmodule hG) :
    (bondProjFormula hG r L i F : Matrix (Fin N) (Fin N) ℂ) =
      F (i.1, Pi.single i.1 ((L / 2 : ℕ) : ℤ)) -
        (L : ℂ) ^ 3 • CoreLean.piProj hG (unitQOneFormula N r L i.1 fun b ↦ F b) := by
  rw [bondProjFormula, ite_eq_left hi]
  rfl

/-- **The formula at a bond which is not central** is the value of the form at the bond. -/
theorem bondProjFormula_of_not_central {i : Fin 4 × Prop} (hi : ¬ i.2)
    (F : Fin 4 × (Fin 4 → ℤ) → G.lieCSubmodule hG) :
    bondProjFormula hG r L i F = F (i.1, Pi.single i.1 ((L / 2 : ℕ) : ℤ)) := by
  rw [bondProjFormula, ite_eq_right hi, sub_zero, LinearMap.proj_apply]

/-- **The formula of `C(1)` reads the box `[-L/2, 3L/2]⁴` only**
(`dependsOn_unitQOneFormula`). -/
theorem dependsOn_bondProjFormula (i : Fin 4 × Prop) :
    DependsOn (bondProjFormula hG r L i) {b | InR (L / 2) b.2} := fun F F' h ↦ by
  have h₀ : F (i.1, Pi.single i.1 ((L / 2 : ℕ) : ℤ)) = F' (i.1, Pi.single i.1 ((L / 2 : ℕ) : ℤ)) :=
    h _ (inR_single _ _)
  by_cases hi : i.2
  · refine Subtype.ext ?_
    rw [coe_bondProjFormula_of_central hG hi, coe_bondProjFormula_of_central hG hi, h₀,
      dependsOn_unitQOneFormula i.1 fun b hb ↦ congrArg Subtype.val (h b hb)]
  · rw [bondProjFormula_of_not_central hG hi, bondProjFormula_of_not_central hG hi, h₀]

/-! ### The values of `C` on the `𝔤^c`-valued forms -/

section Values

variable [NeZero (L * m)] {d : UnitFormData N L m}
  (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
include hV

omit [NeZero L] in
/-- **The complex extension of `C_ℝ` acts as `C` on the `𝔤^c`-valued forms**, in a real average
(Core `def:unit-average`(iii); `coe_extendHom_compressForm1L2_apply`). -/
theorem coe_extend_bondProj_apply (F : Fin 4 × Site (L * m) → G.lieCSubmodule hG)
    (b : Fin 4 × Site (L * m)) :
    ((RealForm.piLp (fun _ ↦ realForm hG) 2).extend (d.bondProj hG) F b :
      Matrix (Fin N) (Fin N) ℂ) = d.proj (fun μ x ↦ F (μ, x)) b.1 b.2 :=
  coe_extendHom_compressForm1L2_apply hG (T := d.proj)
    (fun _ hB ↦ hV.unitProj_apply_mem_lie hG hB) F b

omit [NeZero L] in
/-- **Off the central bonds of the coordinates `C` is the identity**, on the `𝔤^c`-valued forms
(`unitProj_apply_of_forall_ne`), at every configuration with a real average. -/
theorem extend_bondProj_apply_of_forall_ne (F : Fin 4 × Site (L * m) → G.lieCSubmodule hG)
    {b : Fin 4 × Site (L * m)} (hb : ∀ c ∈ d.sets.coarse, unitCentralBond L c ≠ b) :
    (RealForm.piLp (fun _ ↦ realForm hG) 2).extend (d.bondProj hG) F b = F b :=
  Subtype.ext <| (coe_extend_bondProj_apply hG hV F b).trans <| by
    rw [UnitFormData.proj_apply, unitProj_apply_of_forall_ne hb]

variable [NeZero m]

/-- **`C(1)` at a central bond** (Core `def:unit-average`(iii)): at the trivial configuration, the
value of the complex extension of `C_ℝ` at the central bond `b_0(c)` of a coordinate `c` is the
formula `B(b_0(c)) - L³ (L Q̃(1) B)(c)` in the values of the form at the integer offsets from
`L c_-` (`unitProj_one_apply_unitCentralBond`, `smul_unitQ_one_apply_eq_formula`). -/
theorem extend_bondProj_one_apply_unitCentralBond (hr : 0 < d.r) (hL : Odd L) (hm : 2 ≤ m)
    (hd : d.config = 1) (F : Fin 4 × Site (L * m) → G.lieCSubmodule hG) {c : Fin 4 × Site m}
    (hc : c ∈ d.sets.coarse) :
    (RealForm.piLp (fun _ ↦ realForm hG) 2).extend (d.bondProj hG) F (unitCentralBond L c) =
      bondProjFormula hG d.r L (c.1, True) fun b ↦
        F (b.1, scaleSite L c.2 + fun σ ↦ (b.2 σ : ZMod (L * m))) := by
  have hC := coe_extend_bondProj_apply hG hV F (unitCentralBond L c)
  have hmem := hC ▸ Subtype.prop _
  refine Subtype.ext (hC.trans ?_)
  -- `π` is additive (`piL`); upstream states `proj_add`, not `proj_sub`
  have hsub : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      CoreLean.piProj hG (X - Y) = CoreLean.piProj hG X - CoreLean.piProj hG Y :=
    map_sub (piL hG)
  rw [← piProj_self hG hmem, UnitFormData.proj_apply, hd,
    unitProj_one_apply_unitCentralBond hr hL hm hc, smul_unitQ_one_apply_eq_formula hL hm, hsub,
    piProj_self hG (F _).2, CoreLean.proj_smul, coe_bondProjFormula_of_central hG trivial]
  exact congrArg (fun b ↦ (F b : Matrix (Fin N) (Fin N) ℂ) - _) (unitCentralBond_eq_bZero c)

/-- **`C(1)` on all the bonds is one local formula** (Core `def:unit-average`(iii),
`def:unit-walks`(iii)): at the trivial configuration, with all the bonds of the block lattice as
the coordinates and a real average, the complex extension of `C_ℝ` on all the bonds has at a bond
`b` the value `bondProjFormula` of the values of the form at the integer offsets from the base point
of `b` (`centralFrame`), at the central bonds (`extend_bondProj_one_apply_unitCentralBond`) and at
the others (`extend_bondProj_apply_of_forall_ne`). -/
theorem extend_bondProj_one_apply (hr : 0 < d.r) (hL : Odd L) (hm : 2 ≤ m) (hd : d.config = 1)
    (hc : d.sets.coarse = Finset.univ)
    (F : Fin 4 × Site (L * m) → G.lieCSubmodule hG) (b : Fin 4 × Site (L * m)) :
    (RealForm.piLp (fun _ ↦ realForm hG) 2).extend (d.bondProj hG) F b =
      bondProjFormula hG d.r L (centralFrame L b).1 fun b' ↦
        F (b'.1, (centralFrame L b).2 + fun σ ↦ (b'.2 σ : ZMod (L * m))) := by
  by_cases hb : ∃ c, unitCentralBond L c = b
  · obtain ⟨c, rfl⟩ := hb
    rw [centralFrame_unitCentralBond]
    exact extend_bondProj_one_apply_unitCentralBond hG hV hr hL hm hd F (hc ▸ Finset.mem_univ c)
  · rw [extend_bondProj_apply_of_forall_ne hG hV F fun c _ h ↦ hb ⟨c, h⟩,
      bondProjFormula_of_not_central hG (i := (centralFrame L b).1) hb]
    exact congrArg F (Prod.ext rfl (centralFrame_snd_add b).symm)

end Values

end CoreLean.WilsonLoop
