import CoreLean.UnitLatticeIVPairs

/-! # The proof of `thm:unit-lattice`(iv)(b): the isometries of the torus, on a lattice

An isometry `r = (P, t)`, `x ↦ Px + t`, of the torus mapping a lattice onto itself transports a configuration by
`(rU)(rb) = U(b)` (`SignedPerm.config`). Here:
* `isoBondInv`, `isoBondInv_rev`, `config_eq_act`: `rU = act (r⁻¹) U` for the map `r⁻¹` of the bonds, which commutes
  with the reversal;
* `act_act`, `config_decomp`: `rU` is the translation by `t` of the reflections `x_i ↦ -x_i` (for the `i` with
  `ε_{σ⁻¹i} = -1`) of the permutation `σ` of `U`, so that the symmetries of the averages of `lem:average`(iv)
  (`avgG_translate`, `avgG_refl`, `avgG_perm`) apply in turn (`avgG_config`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open AverageHolo LatticePaths

variable {N : ℕ} {n : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The isometry on the sites and the bonds -/

lemma inv_add (y z : Site n) : P.inv (y + z) = P.inv y + P.inv z := by
  funext μ; simp only [inv, Pi.add_apply]; ring

lemma inv_sub (y z : Site n) : P.inv (y - z) = P.inv y - P.inv z := by
  funext μ; simp only [inv, Pi.sub_apply]; ring

lemma inv_neg (y : Site n) : P.inv (-y) = -P.inv y := by
  funext μ; simp only [inv, Pi.neg_apply]; ring

/-- `P⁻¹e_ν = ε_{σ⁻¹ν}e_{σ⁻¹ν}`. -/
lemma inv_unit (ν : Fin 4) :
    P.inv (unit n ν) = if P.neg (P.σ.symm ν) then -unit n (P.σ.symm ν) else unit n (P.σ.symm ν) := by
  funext μ
  by_cases hμ : μ = P.σ.symm ν
  · subst hμ
    simp only [inv, sgn, unit, Equiv.apply_symm_apply, Pi.single_eq_same, mul_one]
    split_ifs <;> simp
  · have h1 : P.σ μ ≠ ν := fun h => hμ (by rw [← h, Equiv.symm_apply_apply])
    simp only [inv, unit, Pi.single_eq_of_ne h1, mul_zero]
    split_ifs <;> simp [Pi.single_eq_of_ne hμ]

/-- **The map `r⁻¹` of the bonds**, `r = (P, t)`: a bond of the direction `ν` at `y` goes to the bond of the direction
`σ⁻¹ν` at `P⁻¹(y - t)`, reversed if `ε_{σ⁻¹ν} = -1`. -/
def isoBondInv (t : Site n) (b : Bond n) : Bond n :=
  ⟨P.inv (b.site - t), P.σ.symm b.dir, if P.neg (P.σ.symm b.dir) then !b.pos else b.pos⟩

lemma isoBondInv_rev (t : Site n) (b : Bond n) : P.isoBondInv t b.rev = (P.isoBondInv t b).rev := by
  obtain ⟨z, ν, s⟩ := b
  have hu := P.inv_unit (n := n) ν
  have ha : P.inv (z + unit n ν - t) = P.inv (z - t) + P.inv (unit n ν) := by
    rw [show z + unit n ν - t = (z - t) + unit n ν by abel, inv_add]
  have hs : P.inv (z - unit n ν - t) = P.inv (z - t) - P.inv (unit n ν) := by
    rw [show z - unit n ν - t = (z - t) - unit n ν by abel, inv_sub]
  cases hf : P.neg (P.σ.symm ν) <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hu <;> cases s <;>
    simp only [isoBondInv, Bond.rev, Bond.plus, hf, ha, hs, hu, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add, ← sub_eq_add_neg]

/-- **`rU = act (r⁻¹) U`**: `(rU)(b) = U(r⁻¹b)` on the positive bonds `b` (`SignedPerm.config`). -/
theorem config_eq_act [NeZero n] (t : Site n) (U : Config N n) : P.config t U = act (P.isoBondInv t) U := by
  funext ν y
  have hu := P.inv_unit (n := n) ν
  simp only [config, act, isoBondInv, Config.val]
  cases hf : P.neg (P.σ.symm ν)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hf] at hu
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hu ⊢
    rw [show y + unit n ν - t = (y - t) + unit n ν by abel, inv_add, hu, ← sub_eq_add_neg]

/-! ### The decomposition into the generators -/

variable [NeZero n]

/-- `act A (act B U) = act (B ∘ A) U` for a map `B` of the bonds commuting with the reversal. -/
lemma act_act [NeZero n] {A B : Bond n → Bond n} (hB : ∀ b, B b.rev = (B b).rev) (U : Config N n) :
    act A (act B U) = act (B ∘ A) U := by
  funext ν z
  show (act B U).val (A ⟨z, ν, true⟩) = U.val (B (A ⟨z, ν, true⟩))
  rw [act_val hB]

/-- The reflection `x_i ↦ -x_i` of the bonds if `ε_{σ⁻¹i} = -1`, else the identity. -/
def reflIfB (i : Fin 4) (b : Bond n) : Bond n := if P.neg (P.σ.symm i) then reflB i b else b

/-- The reflection `x_i ↦ -x_i` of the sites if `ε_{σ⁻¹i} = -1`, else the identity. -/
def reflIfSite (i : Fin 4) (z : Site n) : Site n := if P.neg (P.σ.symm i) then reflSite i z else z

/-- The reflection `x_i ↦ -x_i` of a configuration if `ε_{σ⁻¹i} = -1`, else the identity. -/
def reflIfC [NeZero n] (i : Fin 4) (V : Config N n) : Config N n := if P.neg (P.σ.symm i) then reflC i V else V

/-- The translation of the bonds. -/
def shiftB (s : Site n) (b : Bond n) : Bond n := ⟨b.site + s, b.dir, b.pos⟩

lemma reflIfB_rev (i : Fin 4) (b : Bond n) : P.reflIfB i b.rev = (P.reflIfB i b).rev := by
  unfold reflIfB; split_ifs
  · exact reflB_rev i b
  · rfl

lemma shiftB_rev (s : Site n) (b : Bond n) : shiftB s b.rev = (shiftB s b).rev := by
  obtain ⟨z, ν, p⟩ := b
  cases p <;> simp only [shiftB, Bond.rev, Bond.plus, Bond.mk.injEq, and_true, true_and] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> abel

lemma reflIfC_eq [NeZero n] (i : Fin 4) (V : Config N n) : P.reflIfC i V = act (P.reflIfB i) V := by
  unfold reflIfC reflIfB
  split_ifs
  · rfl
  · funext ν z; rfl

lemma translate_eq_act [NeZero n] (V : Config N n) (t : Site n) :
    StraightExtension.translate V t = act (shiftB (-t)) V := by
  funext ν z
  show V ν (z - t) = V ν (z + -t)
  rw [sub_eq_add_neg]

/-- The four conditional reflections of a site, coordinatewise: `x_j ↦ ε_{σ⁻¹j}x_j`. -/
lemma refl4Site_apply (w : Site n) (j : Fin 4) :
    P.reflIfSite 3 (P.reflIfSite 2 (P.reflIfSite 1 (P.reflIfSite 0 w))) j =
      if P.neg (P.σ.symm j) then -w j else w j := by
  fin_cases j <;> simp only [reflIfSite] <;> split_ifs <;> simp_all [reflSite]

/-- The composite map of the bonds is `r⁻¹`. -/
lemma decomp_bond (t : Site n) (b : Bond n) :
    (permB P.σ.symm ∘ P.reflIfB 3 ∘ P.reflIfB 2 ∘ P.reflIfB 1 ∘ P.reflIfB 0 ∘ shiftB (-t)) b =
      P.isoBondInv t b := by
  obtain ⟨z, ν, p⟩ := b
  have hsite : ∀ (i : Fin 4) (c : Bond n), (P.reflIfB i c).site = P.reflIfSite i c.site := fun i c => by
    unfold reflIfB reflIfSite; split_ifs <;> rfl
  have hdir : ∀ (i : Fin 4) (c : Bond n), (P.reflIfB i c).dir = c.dir := fun i c => by
    unfold reflIfB; split_ifs <;> rfl
  have hpos : ∀ (i : Fin 4) (c : Bond n), (P.reflIfB i c).pos =
      if P.neg (P.σ.symm i) ∧ c.dir = i then !c.pos else c.pos := fun i c => by
    unfold reflIfB reflB; by_cases h1 : P.neg (P.σ.symm i) <;> by_cases h2 : c.dir = i <;> simp [h1, h2]
  simp only [Function.comp, permB, isoBondInv]
  congr 1
  · funext μ
    simp only [permSite, Equiv.symm_symm, hsite, shiftB]
    rw [refl4Site_apply, ← sub_eq_add_neg]
    simp only [inv, sgn, Equiv.symm_apply_apply]
    split_ifs <;> ring
  · simp only [hdir, shiftB]
  · simp only [hpos, hdir, shiftB]
    fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] <;>
      split_ifs <;> simp_all

/-- **The decomposition of `rU`** into the generators: the permutation `σ`, the reflections `x_i ↦ -x_i` for the
`i` with `ε_{σ⁻¹i} = -1`, and the translation by `t`. -/
theorem config_decomp [NeZero n] (t : Site n) (U : Config N n) :
    P.config t U = StraightExtension.translate
      (P.reflIfC 0 (P.reflIfC 1 (P.reflIfC 2 (P.reflIfC 3 (permC P.σ U))))) t := by
  have hp : ∀ b : Bond n, permB P.σ.symm b.rev = (permB P.σ.symm b).rev := permB_rev P.σ.symm
  have h3 : ∀ b : Bond n, (permB P.σ.symm ∘ P.reflIfB 3) b.rev = ((permB P.σ.symm ∘ P.reflIfB 3) b).rev :=
    fun b => by simp only [Function.comp, P.reflIfB_rev, hp]
  have h2 : ∀ b : Bond n, ((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) b.rev =
      (((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) b).rev :=
    fun b => by simp only [Function.comp, P.reflIfB_rev, hp]
  have h1 : ∀ b : Bond n, (((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) ∘ P.reflIfB 1) b.rev =
      ((((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) ∘ P.reflIfB 1) b).rev :=
    fun b => by simp only [Function.comp, P.reflIfB_rev, hp]
  have h0 : ∀ b : Bond n, ((((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) ∘ P.reflIfB 1) ∘ P.reflIfB 0) b.rev =
      (((((permB P.σ.symm ∘ P.reflIfB 3) ∘ P.reflIfB 2) ∘ P.reflIfB 1) ∘ P.reflIfB 0) b).rev :=
    fun b => by simp only [Function.comp, P.reflIfB_rev, hp]
  rw [translate_eq_act, P.reflIfC_eq, P.reflIfC_eq, P.reflIfC_eq, P.reflIfC_eq, permC, act_act hp, act_act h3,
    act_act h2, act_act h1, act_act h0, config_eq_act]
  congr 1
  funext b
  exact (P.decomp_bond t b).symm

/-! ### The averages -/

lemma refl4Site_apply' (w : Site n) (j : Fin 4) :
    P.reflIfSite 0 (P.reflIfSite 1 (P.reflIfSite 2 (P.reflIfSite 3 w))) j =
      if P.neg (P.σ.symm j) then -w j else w j := by
  fin_cases j <;> simp only [reflIfSite] <;> split_ifs <;> simp_all [reflSite]

/-- `Px` through the generators: the permutation `σ`, then the conditional reflections. -/
lemma apply_decomp (z : Site n) :
    P.apply z = P.reflIfSite 0 (P.reflIfSite 1 (P.reflIfSite 2 (P.reflIfSite 3 (permSite P.σ z)))) := by
  funext j
  rw [refl4Site_apply']
  simp only [apply, sgn, permSite]
  split_ifs <;> ring

/-- The signed length after a conditional reflection. -/
def flipIf (c : Prop) [Decidable c] (L : ℤ) : ℤ := if c then -L else L

/-- A conditional reflection moves the averages: `M(R_iY)(R_ic) = M(Y)(c)` (`avgG_refl`). -/
lemma avgG_reflIf (inN : GLN → Prop) (log : GLN → Mat) (i : Fin 4) (Y : Config N n) (w : Site n) (κ : Fin 4)
    (h : ℕ) (L : ℤ) :
    avgG inN log (P.reflIfC i Y) (P.reflIfSite i w) κ h (flipIf (P.neg (P.σ.symm i) = true ∧ κ = i) L) =
      avgG inN log Y w κ h L := by
  by_cases hf : P.neg (P.σ.symm i) = true
  · simp only [reflIfC, reflIfSite, flipIf, hf, ↓reduceIte, true_and]
    exact avgG_refl inN log i Y w κ h L
  · simp only [reflIfC, reflIfSite, flipIf, hf, ↓reduceIte, false_and, Bool.false_eq_true]

/-- Only the reflection in the direction of the bond changes the sign of the length. -/
lemma flip4 (κ' : Fin 4) (L : ℤ) :
    flipIf (P.neg (P.σ.symm 0) = true ∧ κ' = 0) (flipIf (P.neg (P.σ.symm 1) = true ∧ κ' = 1)
      (flipIf (P.neg (P.σ.symm 2) = true ∧ κ' = 2) (flipIf (P.neg (P.σ.symm 3) = true ∧ κ' = 3) L))) =
      flipIf (P.neg (P.σ.symm κ') = true) L := by
  fin_cases κ' <;> simp [flipIf]

/-- **`lem:average`(iv) for the isometries**: `M(rV)(rc) = M(V)(c)` for the family `𝐆`, every logarithm and every
configuration, `rc` being the bond `(Pz + t, Pz + t + L'e_{σκ})` with `L' = ε_κL` (`config_decomp`, `avgG_translate`,
`avgG_reflIf`, `avgG_perm`). -/
theorem avgG_config (inN : GLN → Prop) (log : GLN → Mat) (t z : Site n) (V : Config N n) (κ : Fin 4) (h : ℕ)
    (L : ℤ) :
    avgG inN log (P.config t V) (P.apply z + t) (P.σ κ) h (if P.neg κ then -L else L) =
      avgG inN log V z κ h L := by
  have e : (if P.neg κ = true then -L else L) =
      flipIf (P.neg (P.σ.symm 0) = true ∧ P.σ κ = 0) (flipIf (P.neg (P.σ.symm 1) = true ∧ P.σ κ = 1)
        (flipIf (P.neg (P.σ.symm 2) = true ∧ P.σ κ = 2) (flipIf (P.neg (P.σ.symm 3) = true ∧ P.σ κ = 3) L))) := by
    rw [flip4]
    simp only [flipIf, Equiv.symm_apply_apply]
  rw [config_decomp, avgG_translate, apply_decomp, e, avgG_reflIf, avgG_reflIf, avgG_reflIf, avgG_reflIf, avgG_perm]

lemma apply_inv' (w : Site n) : P.apply (P.inv w) = w := by
  funext ν
  simp only [apply, inv, sgn, Equiv.apply_symm_apply]
  split_ifs <;> ring

lemma inv_apply' (w : Site n) : P.inv (P.apply w) = w := by
  funext μ
  simp only [apply, inv, sgn, Equiv.symm_apply_apply]
  split_ifs <;> ring

/-- **The bond of negative length with `Log`**: `M(V)((y + Le_κ, y)) = M(V)((y, y + Le_κ))⁻¹` when the loops of
`(y, y + Le_κ)` are within `¼` of `id` (`avgLogZ_neg`, `avgLogURev_eq`). -/
lemma avgG_neg_log {N : ℕ} (V : Config N n) (y : Site n) (κ : Fin 4) (h : ℕ)
    (hV : ∀ x Γ Γ', ‖((V.hol (lpath y κ (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) :
    avgG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) V
        (ofs y (Pi.single κ ((2 * h + 1 : ℕ) : ℤ))) κ h (-((2 * h + 1 : ℕ) : ℤ)) =
      (avgG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) V y κ h ((2 * h + 1 : ℕ) : ℤ))⁻¹ := by
  unfold avgG
  rw [← avgLogZ_eq_avgZ, ← avgLogZ_eq_avgZ, avgLogZ_neg, avgLogURev_eq V y κ _ _ _ hV, avgLogU_eq_avgLogZ]

end SignedPerm

namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages

variable {N : ℕ} (P : SignedPerm) (h m k : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma up_neg' (j : ℕ) (hj : j < k) (y : Site (nn h m k (j + 1))) : up h m k j (-y) = -up h m k j y := by
  have h0 : up h m k j 0 = 0 := by funext ν; simp [up]
  have e := LevelsBridge.up_add h m k j hj y (-y)
  rw [add_neg_cancel, h0] at e
  exact (neg_eq_of_add_eq_zero_right e.symm).symm

/-- `L(Pz) = P(Lz)`. -/
lemma up_applyP (j : ℕ) (hj : j < k) (z : Site (nn h m k (j + 1))) :
    up h m k j (P.apply z) = P.apply (up h m k j z) := by
  funext ν
  have hneg : ∀ a : ZMod (nn h m k (j + 1)),
      (((2 * h + 1) * (-a).val : ℕ) : ZMod (nn h m k j)) = -(((2 * h + 1) * a.val : ℕ) : ZMod (nn h m k j)) :=
    fun a => congrFun (up_neg' h m k j hj (fun _ => a)) ν
  show (((2 * h + 1) * (P.apply z ν).val : ℕ) : ZMod (nn h m k j)) = P.apply (up h m k j z) ν
  simp only [apply, sgn]
  split_ifs
  · rw [neg_one_mul, neg_one_mul]
    exact hneg _
  · rw [one_mul, one_mul]
    rfl

/-- **The averaged configurations are transported**: `M(rV) = r'M(V)` for the isometry `r = (P, Lt')` of `T^{(j)}`
and `r' = (P, t')` of `T^{(j+1)}`, if the loops of the bonds of `rV` in the reflected directions are within `¼` of
`id`: the bond `rc` of a bond `c` in a direction `κ` with `ε_κ = 1` is the positive bond `(Lr'y, σκ)`
(`avgG_config`); for `ε_κ = -1` it is the reversed bond, whose average is the inverse (`avgG_neg_log`). -/
theorem Mcfg_config (j : ℕ) (hj : j < k) (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (hloops : ∀ (κ' : Fin 4) (y' : Site (nn h m k (j + 1))), P.neg (P.σ.symm κ') = true →
      ∀ x Γ Γ', ‖(((P.config (up h m k j t') V).hol (lpath (up h m k j y') κ' (2 * h + 1) (BlockPaths.offP h)
        (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 1 / 4) :
    Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j (P.config (up h m k j t') V) =
      P.config t' (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V) := by
  have hL : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  funext κ' y'
  obtain ⟨κ, rfl⟩ : ∃ κ, κ' = P.σ κ := ⟨P.σ.symm κ', (Equiv.apply_symm_apply _ _).symm⟩
  simp only [config, Mcfg, Equiv.symm_apply_apply]
  by_cases hf : P.neg κ = true
  · rw [if_pos hf]
    have hP := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) (up h m k j t')
      (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) V κ h (2 * h + 1)
    rw [if_pos hf] at hP
    have e2 : P.apply (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) + up h m k j t' =
        ofs (up h m k j y') (Pi.single (P.σ κ) ((2 * h + 1 : ℕ) : ℤ)) := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel,
        LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit, ofs_single, natCast_zsmul]
    have hl := hloops (P.σ κ) y' (by rw [Equiv.symm_apply_apply]; exact hf)
    rw [e2, ← hL, avgG_neg_log _ _ _ _ hl, hL] at hP
    rw [← hP, inv_inv]
  · rw [if_neg hf]
    have hP := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) (up h m k j t')
      (up h m k j (P.inv (y' - t'))) V κ h (2 * h + 1)
    rw [if_neg hf] at hP
    have e1 : up h m k j y' = P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t' := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel]
    rw [e1]
    exact hP

/-- **The averaged configurations of all the levels are transported**: for translations `t_j` of the levels with
`Lt_{j+1} = t_j` (`j < J ≤ k`), `Mʲ(r₀U) = r_jMʲ(U)` for `j ≤ J`, if at every level `j < J` the loops of the bonds of
`Mʲ(r₀U)` in the reflected directions are within `¼` of `id` (`Mcfg_config`, by induction). -/
theorem Mpow_config (J : ℕ) (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (hloops : ∀ j < J, ∀ (κ' : Fin 4) (y' : Site (nn h m k (j + 1))), P.neg (P.σ.symm κ') = true →
      ∀ x Γ Γ', ‖(((Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j).hol
        (lpath (up h m k j y') κ' (2 * h + 1) (BlockPaths.offP h) (BlockPaths.ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤
          1 / 4) :
    ∀ j ≤ J, Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (P.config (t 0) U) j =
      P.config (t j) (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j)
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := Mpow_config J hJ t ht U hloops j (by omega)
    have hl := hloops j (by omega)
    rw [ih, ← ht j (by omega)] at hl
    rw [Mpow, Mpow, ih, ← ht j (by omega)]
    exact P.Mcfg_config h m k j (by omega) (t (j + 1)) _ hl

end SignedPerm
end RetainedSmallField

/-! ### The mean does not depend on the base -/

namespace MeanTransports

open GroupMean NormedSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The exponents `Y_i = (1/i)Log(W_iW_a⁻¹)` of a family relative to its member `W_a`. -/
def expsRel {n : ℕ} (W : Fin n → GLN) (a : Fin n) : Fin n → Mat :=
  fun i => (1 / Complex.I : ℂ) • LogM ((W i * (W a)⁻¹ : GLN) : Mat)

/-- `e^{i(1/i)Log w} = w` for `‖w - 1‖ < 1`. -/
lemma expU_I_log {w : GLN} (hw : ‖(w : Mat) - 1‖ < 1) :
    expU (Complex.I • ((1 / Complex.I : ℂ) • LogM (w : Mat))) = w := by
  apply Units.ext
  rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM hw]

/-- **The base change of the mean**: for a family `W_i` whose quotients by `W_a` and by `W_b` are within the
domain of `Log` with exponents smaller than `2^{-10}`, the means relative to `W_a` and to `W_b` agree. The mean
`M = e^{iV_a}W_a` solves `Σ_iLog(W_iM⁻¹) = 0` (`mean_spec`), and `M = e^{iZ}W_b` with `Z = ψ(V_a, -Y^a_b)`,
`‖Z‖ ≤ 1/256`, so that `Z = V_b` (`mean_unique`). -/
theorem mean_base_change {n : ℕ} (hn : 0 < n) (W : Fin n → GLN) (a b : Fin n)
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) (hWb : ∀ i, ‖((W i * (W b)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hYa : ∀ i, ‖expsRel W a i‖ < 1 / 1024) (hYb : ∀ i, ‖expsRel W b i‖ < 1 / 1024) :
    mean (expsRel W a) (W a) = mean (expsRel W b) (W b) := by
  have hYa' : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512 := fun i => by linarith [hYa i]
  have hYb' : ∀ i, ‖expsRel W b i‖ ≤ 1 / 512 := fun i => by linarith [hYb i]
  have hea : ∀ i, expU (Complex.I • expsRel W a i) * W a = W i := fun i => by
    rw [expsRel, expU_I_log (hWa i), inv_mul_cancel_right]
  have heb : ∀ i, expU (Complex.I • expsRel W b i) * W b = W i := fun i => by
    rw [expsRel, expU_I_log (hWb i), inv_mul_cancel_right]
  have hspec := mean_spec hn hYa' (W a)
  simp only [hea] at hspec
  have hVa : ‖meanV (expsRel W a)‖ ≤ 2 * (1 / 1024) :=
    norm_meanV_le hn hYa' (1 / 1024) (fun i => (hYa i).le)
  have hYab : ‖expsRel W a b‖ ≤ 1 / 1024 := (hYa b).le
  have hZle : ‖psi (meanV (expsRel W a)) (-expsRel W a b)‖ ≤ 1 / 256 := by
    have := LatticeKappa.norm_psi_le' (A := meanV (expsRel W a)) (B := -expsRel W a b) (by linarith)
      (by rw [norm_neg]; linarith)
    rw [norm_neg] at this
    nlinarith [norm_nonneg (meanV (expsRel W a)), norm_nonneg (expsRel W a b)]
  have hM : mean (expsRel W a) (W a) = expU (Complex.I • psi (meanV (expsRel W a)) (-expsRel W a b)) * W b := by
    have h1 : W a = expU (Complex.I • -expsRel W a b) * W b := by
      rw [expU_I_neg, ← hea b, inv_mul_cancel_left]
    rw [mean, h1, ← mul_assoc]
    congr 1
    apply Units.ext
    rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi]
    rw [norm_neg]
    have := Real.log_two_gt_d9
    linarith
  have hu := mean_unique hn hYb' (W b) hZle (by simp only [heb, ← hM]; exact hspec)
  rw [hM, hu]
  rfl

/-- **The mean of a reindexed family**: if `W'_{e(i)} = W_i`, the mean of `W'` relative to `W'_{e(a)}` is that of `W`
relative to `W_a` (the equation `Σ_iLog(W_iM⁻¹) = 0` is invariant, `mean_unique`). -/
theorem mean_reindex {n n' : ℕ} (hn : 0 < n) (W : Fin n → GLN) (W' : Fin n' → GLN) (e : Fin n ≃ Fin n')
    (he : ∀ i, W' (e i) = W i) (a : Fin n)
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) (hYa : ∀ i, ‖expsRel W a i‖ ≤ 1 / 512) :
    mean (expsRel W' (e a)) (W' (e a)) = mean (expsRel W a) (W a) := by
  have hn' : 0 < n' := (e ⟨0, hn⟩).pos
  have hW' : ∀ i', W' i' = W (e.symm i') := fun i' => by rw [← he, Equiv.apply_symm_apply]
  have hrel : ∀ i', expsRel W' (e a) i' = expsRel W a (e.symm i') := fun i' => by
    simp only [expsRel, hW', Equiv.symm_apply_apply]
  have hY' : ∀ i', ‖expsRel W' (e a) i'‖ ≤ 1 / 512 := fun i' => by rw [hrel]; exact hYa _
  have hdom' : ∀ i', ‖((W' i' * (W' (e a))⁻¹ : GLN) : Mat) - 1‖ < 1 := fun i' => by
    rw [hW', hW', Equiv.symm_apply_apply]; exact hWa _
  have hea' : ∀ i', expU (Complex.I • expsRel W' (e a) i') * W' (e a) = W' i' := fun i' => by
    rw [expsRel, expU_I_log (hdom' i'), inv_mul_cancel_right]
  have hea : ∀ i, expU (Complex.I • expsRel W a i) * W a = W i := fun i => by
    rw [expsRel, expU_I_log (hWa i), inv_mul_cancel_right]
  have hspec := mean_spec hn hYa (W a)
  simp only [hea] at hspec
  have hZ := (meanV_spec hn hYa).1
  have hu := mean_unique hn' hY' (W' (e a)) hZ (by
    simp only [hea']
    rw [he a]
    show ∑ i', LogM ((W' i' * (mean (expsRel W a) (W a))⁻¹ : GLN) : Mat) = 0
    rw [← e.sum_comp]
    simp only [he]
    exact hspec)
  show expU (Complex.I • meanV (expsRel W' (e a))) * W' (e a) = expU (Complex.I • meanV (expsRel W a)) * W a
  rw [← hu, he]

/-- **The means of two families matched by a bijection agree**, each relative to any of its members, when both
families have small exponents relative to their bases (`mean_base_change`, `mean_reindex`). -/
theorem mean_family_eq {n n' : ℕ} (hn : 0 < n) (W : Fin n → GLN) (W' : Fin n' → GLN) (e : Fin n ≃ Fin n')
    (he : ∀ i, W' (e i) = W i) (a : Fin n) (b' : Fin n')
    (hWa : ∀ i, ‖((W i * (W a)⁻¹ : GLN) : Mat) - 1‖ < 1) (hYa : ∀ i, ‖expsRel W a i‖ < 1 / 1024)
    (hWb : ∀ i', ‖((W' i' * (W' b')⁻¹ : GLN) : Mat) - 1‖ < 1) (hYb : ∀ i', ‖expsRel W' b' i'‖ < 1 / 1024) :
    mean (expsRel W' b') (W' b') = mean (expsRel W a) (W a) := by
  have hn' : 0 < n' := (e ⟨0, hn⟩).pos
  have hW' : ∀ i', W' i' = W (e.symm i') := fun i' => by rw [← he, Equiv.apply_symm_apply]
  have hrel : ∀ i', expsRel W' (e a) i' = expsRel W a (e.symm i') := fun i' => by
    simp only [expsRel, hW', Equiv.symm_apply_apply]
  rw [mean_base_change hn' W' b' (e a) hWb
    (fun i' => by rw [hW', hW', Equiv.symm_apply_apply]; exact hWa _) hYb (fun i' => by rw [hrel]; exact hYa _)]
  exact mean_reindex hn W W' e he a hWa (fun i => by linarith [hYa i])

end MeanTransports

/-! ### The transports of two matched families of paths -/

namespace RelativeAverage

open BlockPaths MeanTransports

variable {N : ℕ}

/-- **The transports agree** when the paths of `𝐆(y, x)` at `V` and of `𝐆(y', x')` at `V'` are matched by a bijection
with the same values, and both transports are good (`GoodAt`): both are means of the same family relative to
members of it (`mean_family_eq`). -/
theorem trans_eq_of_bij {n n' : ℕ} [NeZero n] [NeZero n'] (V : Config N n) (V' : Config N n') (y : Site n)
    (y' : Site n') (h : ℕ) (x x' : Pts h) (E : Ords (offP h x) ≃ Ords (offP h x'))
    (hE : ∀ Γ, holG V' y' h x' (E Γ) = holG V y h x Γ) (hg : GoodAt V y h) (hg' : GoodAt V' y' h) :
    trans V' y' h x' = trans V y h x :=
  mean_family_eq (card_ords_pos _) (fun i => holG V y h x (enumG h x i))
    (fun i' => holG V' y' h x' (enumG h x' i')) ((enumG h x).trans (E.trans (enumG h x').symm))
    (fun i => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hE]) ⟨0, card_ords_pos _⟩
    ⟨0, card_ords_pos _⟩ (fun i => hg.1 x i)
    (fun i => lt_of_le_of_lt (norm_le_pi_norm (expsG V y h x) i) (hg.2 x)) (fun i' => hg'.1 x' i')
    (fun i' => lt_of_le_of_lt (norm_le_pi_norm (expsG V' y' h x') i') (hg'.2 x'))

end RelativeAverage

/-! ### The paths of the blocks under the isometries -/

namespace RetainedSmallField
namespace SignedPerm

open AverageHolo LatticePaths BlockPaths RelativeAverage

variable {N : ℕ} {n : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma inv_dvec (ν : Fin 4) (s : Bool) :
    P.inv (dvec ν s : Site n) = dvec (P.σ.symm ν) (if P.neg (P.σ.symm ν) then !s else s) := by
  have hu := P.inv_unit (n := n) ν
  cases s <;> cases hf : P.neg (P.σ.symm ν) <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hu <;>
    simp [dvec, inv_neg, hu, hf]

lemma map_isoBondInv_seg (t : Site n) (ν : Fin 4) (s : Bool) :
    ∀ (k : ℕ) (z : Site n), (seg ν s z k).map (P.isoBondInv t) =
      seg (P.σ.symm ν) (if P.neg (P.σ.symm ν) then !s else s) (P.inv (z - t)) k
  | 0, _ => rfl
  | k + 1, z => by
    simp only [seg, List.map_cons]
    rw [map_isoBondInv_seg t ν s k, show z + dvec ν s - t = (z - t) + dvec ν s by abel, inv_add, inv_dvec]
    rfl

lemma map_isoBondInv_segZ [NeZero n] (t : Site n) (ν : Fin 4) (z : Site n) (k : ℤ) :
    (segZ ν z k).map (P.isoBondInv t) =
      segZ (P.σ.symm ν) (P.inv (z - t)) (if P.neg (P.σ.symm ν) then -k else k) := by
  rw [segZ_eq, segZ_eq, map_isoBondInv_seg]
  by_cases hf : P.neg (P.σ.symm ν) = true
  · simp only [hf, ↓reduceIte, Int.natAbs_neg]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [seg]
    · congr 1
      unfold LatticePaths.sgn
      by_cases h0 : 0 ≤ k
      · have : ¬ (0 ≤ -k) := by omega
        simp [h0, this] <;> omega
      · have : 0 ≤ -k := by omega
        simp [h0, this] <;> omega
  · simp [hf]

/-- The signed permutation of integer offsets, `(Pv)_ν = ε_{σ⁻¹ν}v_{σ⁻¹ν}`. -/
def intP (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun ν => if P.neg (P.σ.symm ν) then -v (P.σ.symm ν) else v (P.σ.symm ν)

lemma intP_zero : P.intP 0 = 0 := by
  funext ν; simp [intP]

lemma intP_apply_σ (v : Fin 4 → ℤ) (μ : Fin 4) : P.intP v (P.σ μ) = if P.neg μ then -v μ else v μ := by
  simp only [intP, Equiv.symm_apply_apply]

lemma intP_add_single (o v : Fin 4 → ℤ) (μ : Fin 4) :
    P.intP o + Pi.single (P.σ μ) (P.intP v (P.σ μ)) = P.intP (o + Pi.single μ (v μ)) := by
  funext ν
  by_cases hν : ν = P.σ μ
  · subst hν
    simp only [Pi.add_apply, Pi.single_eq_same, intP, Equiv.symm_apply_apply]
    split_ifs <;> ring
  · have h1 : P.σ.symm ν ≠ μ := fun h => hν (by rw [← h, Equiv.apply_symm_apply])
    simp only [Pi.add_apply, Pi.single_eq_of_ne hν, intP, Pi.single_eq_of_ne h1]
    split_ifs <;> ring

lemma inv_ofs [NeZero n] (t y : Site n) (o : Fin 4 → ℤ) : P.inv (ofs (P.apply y + t) (P.intP o) - t) = ofs y o := by
  funext μ
  simp only [inv, ofs, apply, intP, sgn, Pi.add_apply, Pi.sub_apply, Equiv.symm_apply_apply]
  split_ifs <;> push_cast <;> ring

/-- **The stairs under `r⁻¹`**: the stair of `rc` from `ry` with the offsets `Pv` and the ordering `σl` goes to the
stair from `y` with the offsets `v` and the ordering `l`. -/
lemma map_isoBondInv_stair [NeZero n] (t y : Site n) (v : Fin 4 → ℤ) :
    ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ),
      (stair (P.apply y + t) (P.intP v) (l.map P.σ) (P.intP o)).map (P.isoBondInv t) = stair y v l o
  | [], _ => rfl
  | μ :: l, o => by
    simp only [List.map_cons, stair, List.map_append]
    rw [map_isoBondInv_segZ, inv_ofs, Equiv.symm_apply_apply, intP_add_single, map_isoBondInv_stair t y v l,
      intP_apply_σ]
    have e : (if P.neg μ = true then -(if P.neg μ = true then -v μ else v μ) else
        (if P.neg μ = true then -v μ else v μ)) = v μ := by
      split_ifs <;> simp
    rw [e]

/-- The image `Px` of a point of a block. -/
def ptsP {h : ℕ} (x : Pts h) : Pts h :=
  fun ν => if P.neg (P.σ.symm ν) then Fin.rev (x (P.σ.symm ν)) else x (P.σ.symm ν)

lemma offP_ptsP {h : ℕ} (x : Pts h) : offP h (P.ptsP x) = P.intP (offP h x) := by
  funext ν
  have hx := (x (P.σ.symm ν)).isLt
  simp only [ptsP, offP, intP]
  split_ifs
  · simp only [Fin.val_rev]; omega
  · rfl

lemma supp_intP (v : Fin 4 → ℤ) : supp (P.intP v) = supp (fun ν => v (P.σ.symm ν)) := by
  unfold supp
  refine List.filter_congr fun ν _ => ?_
  simp only [intP]
  split_ifs <;> simp

/-- The orderings of `𝐆(y, x)` and of `𝐆(ry, Px)`: `Γ ↦ σΓ`. -/
def ordsP (h : ℕ) (x : Pts h) : Ords (offP h x) ≃ Ords (offP h (P.ptsP x)) where
  toFun Γ := ⟨Γ.1.map P.σ, by
    rw [offP_ptsP, supp_intP]
    exact ords_map_mem P.σ rfl Γ⟩
  invFun Γ := ⟨Γ.1.map P.σ.symm, by
    obtain ⟨l, hl⟩ := Γ
    have hm : l ∈ (supp (fun ν => offP h x (P.σ.symm ν))).permutations.toFinset := by
      rw [offP_ptsP, supp_intP] at hl
      exact hl
    exact ords_map_mem P.σ.symm (v := fun ν => offP h x (P.σ.symm ν)) (by funext ν; simp) ⟨l, hm⟩⟩
  left_inv Γ := Subtype.ext (by simp [List.map_map])
  right_inv Γ := Subtype.ext (by simp [List.map_map])

/-- **The paths of the blocks are transported**: `(rV)(σΓ) = V(Γ)` for the paths `Γ` of `𝐆(y, x)` and `σΓ` of
`𝐆(ry, Px)` (`stair_ordG`, `config_eq_act`, `map_isoBondInv_stair`). -/
lemma holG_config [NeZero n] (t y : Site n) (V : Config N n) (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) :
    holG (P.config t V) (P.apply y + t) h (P.ptsP x) (P.ordsP h x Γ) = holG V y h x Γ := by
  unfold holG
  rw [stair_ordG, stair_ordG]
  have hm : ∀ l, stair (P.apply y + t) (offP h (P.ptsP x)) l 0 = stair (P.apply y + t) (P.intP (offP h x)) l 0 :=
    fun l => by rw [offP_ptsP]
  rw [hm, show (P.ordsP h x Γ).1 = Γ.1.map P.σ from rfl, ← P.intP_zero, config_eq_act, act_hol (P.isoBondInv_rev t),
    map_isoBondInv_stair, P.intP_zero]

/-- **The transports are transported**: `(rV)(ry, Px) = V(y, x)` when the transports from `y` at `V` and from `ry`
at `rV` are good (`trans_eq_of_bij`, `holG_config`). -/
theorem trans_config [NeZero n] (t y : Site n) (V : Config N n) (h : ℕ) (x : Pts h) (hg : GoodAt V y h)
    (hg' : GoodAt (P.config t V) (P.apply y + t) h) :
    trans (P.config t V) (P.apply y + t) h (P.ptsP x) = trans V y h x :=
  trans_eq_of_bij V (P.config t V) y (P.apply y + t) h x (P.ptsP x) (P.ordsP h x)
    (fun Γ => P.holG_config t y V h x Γ) hg hg'

/-! ### The moved configurations and the first order of the transports -/

/-- The transport of the forms of `isoForm` is the exponent of `r(e^{iB}U)` relative to `rU` (`actF`). -/
lemma isoForm_eq_actF [NeZero n] (t : Site n) (U : Config N n) (B : Form1 N n) :
    RetainedUnit.isoForm P t U B = actF (P.isoBondInv t) U B := by
  funext ν y
  have hu := P.inv_unit (n := n) ν
  simp only [RetainedUnit.isoForm, form, actF, Yb, isoBondInv]
  cases hf : P.neg (P.σ.symm ν)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hf] at hu
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hu ⊢
    rw [inv_add, hu, ← sub_eq_add_neg]

/-- **`r(e^{iB}U) = e^{iB'}rU`** with `B'` the transport `isoForm` of `B` at `U` (`act_moveC`). -/
theorem moveC_config [NeZero n] (t : Site n) (U : Config N n) (B : Form1 N n) :
    P.config t (moveC U B) = moveC (P.config t U) (RetainedUnit.isoForm P t U B) := by
  rw [config_eq_act, config_eq_act, act_moveC, isoForm_eq_actF]

/-- The transport of the forms at `U` as a continuous linear map. -/
def isoFormL [NeZero n] (t : Site n) (U : Config N n) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := RetainedUnit.isoForm P t U
      map_add' := fun A B => by
        funext ν y
        simp only [RetainedUnit.isoForm, form, Pi.add_apply]
        split_ifs <;> simp only [Ad_add, neg_add]
      map_smul' := fun c A => by
        funext ν y
        simp only [RetainedUnit.isoForm, form, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp only [Ad_smul, smul_neg] }

lemma isoFormL_apply [NeZero n] (t : Site n) (U : Config N n) (B : Form1 N n) :
    P.isoFormL t U B = RetainedUnit.isoForm P t U B := rfl

/-- **The first order of the transports is transported**: `B̃_{rV}(ry, Px)(B') = B̃_V(y, x)(B)` for the transport
`B'` of `B` at `V`, when the transports from `y` at `V` and from `ry` at `rV` are good: near `B = 0` both moved
configurations stay good (`eventually_goodAt`), `r(e^{iB}V) = e^{iB'}rV` (`moveC_config`), and the transports agree
there (`trans_config`); the derivatives at `0` agree through the chain rule. -/
theorem Btil_config [NeZero n] (t y : Site n) (V : Config N n) (h : ℕ) (x : Pts h) (hg : GoodAt V y h)
    (hg' : GoodAt (P.config t V) (P.apply y + t) h) (B : Form1 N n) :
    RetainedUnit.Btil (P.config t V) (P.apply y + t) h (P.ptsP x) (RetainedUnit.isoForm P t V B) =
      RetainedUnit.Btil V y h x B := by
  have hT0 : Filter.Tendsto (P.isoFormL t V) (nhds 0) (nhds 0) := by
    have := (P.isoFormL t V).continuous.tendsto 0
    rwa [map_zero] at this
  have hev : (RetainedUnit.bFun (P.config t V) (P.apply y + t) h (P.ptsP x) ∘ P.isoFormL t V) =ᶠ[nhds 0]
      RetainedUnit.bFun V y h x := by
    filter_upwards [eventually_goodAt hg, hT0.eventually (eventually_goodAt hg')] with B h1 h2
    rw [isoFormL_apply, ← moveC_config] at h2
    simp only [Function.comp_apply, RetainedUnit.bFun, isoFormL_apply, ← moveC_config]
    rw [P.trans_config t y (moveC V B) h x h1 h2, P.trans_config t y V h x hg hg']
  have hd : DifferentiableAt ℂ (RetainedUnit.bFun (P.config t V) (P.apply y + t) h (P.ptsP x))
      (P.isoFormL t V 0) := by
    rw [map_zero]
    exact RetainedUnit.bFun_differentiableAt hg' (P.ptsP x)
  have hcomp : fderiv ℂ (RetainedUnit.bFun (P.config t V) (P.apply y + t) h (P.ptsP x) ∘ P.isoFormL t V) 0 =
      (RetainedUnit.Btil (P.config t V) (P.apply y + t) h (P.ptsP x)).comp (P.isoFormL t V) := by
    rw [fderiv_comp 0 hd (P.isoFormL t V).differentiableAt, ContinuousLinearMap.fderiv, map_zero]
    rfl
  have e := congrArg (fun F : Form1 N n →L[ℂ] Matrix (Fin N) (Fin N) ℂ => F B) (hcomp.symm.trans hev.fderiv_eq)
  exact e

/-- The transport of the forms is injective: every value of `B` is a value of `isoForm B`, up to `-Ad_g`. -/
lemma isoForm_injective [NeZero n] (t : Site n) (U : Config N n) : Function.Injective (RetainedUnit.isoForm P t U) := by
  intro A B hAB
  funext μ z
  by_cases hf : P.neg μ = true
  · have e := congrFun (congrFun hAB (P.σ μ)) (P.apply z + t - unit n (P.σ μ))
    have hw : P.apply z + t - unit n (P.σ μ) - t + unit n (P.σ μ) = P.apply z := by abel
    simp only [RetainedUnit.isoForm, form, Equiv.symm_apply_apply, hf, ↓reduceIte, hw, inv_apply',
      neg_inj] at e
    calc A μ z = Ad (U μ z)⁻¹⁻¹ (Ad (U μ z)⁻¹ (A μ z)) := (Ad_inv_Ad _ _).symm
      _ = Ad (U μ z)⁻¹⁻¹ (Ad (U μ z)⁻¹ (B μ z)) := by rw [e]
      _ = B μ z := Ad_inv_Ad _ _
  · have e := congrFun (congrFun hAB (P.σ μ)) (P.apply z + t)
    simp only [RetainedUnit.isoForm, form, Equiv.symm_apply_apply, hf, Bool.false_eq_true, ↓reduceIte,
      add_sub_cancel_right, inv_apply'] at e
    exact e

/-- The transport of the forms at `U` as a continuous linear equivalence. -/
def isoFormCLE [NeZero n] (t : Site n) (U : Config N n) : Form1 N n ≃L[ℂ] Form1 N n :=
  (LinearEquiv.ofInjectiveEndo (P.isoFormL t U).toLinearMap (P.isoForm_injective t U)).toContinuousLinearEquiv

lemma isoFormCLE_apply [NeZero n] (t : Site n) (U : Config N n) (B : Form1 N n) :
    P.isoFormCLE t U B = RetainedUnit.isoForm P t U B := rfl

lemma avgM_eq_avgG [NeZero n] (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    avgM V y μ h = avgG (fun _ => True) (fun W => LogM (W : Mat)) V y μ h ((2 * h + 1 : ℕ) : ℤ) := by
  unfold avgM avgG
  rw [avgLogU_eq_avgLogZ, avgLogZ_eq_avgZ]

/-- **The average of a bond in a direction which is not reflected is transported**: `M(rV)(rc) = M(V)(c)`. -/
lemma avgM_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false) :
    avgM (P.config t V) (P.apply y + t) (P.σ μ) h = avgM V y μ h := by
  rw [avgM_eq_avgG, avgM_eq_avgG]
  have e := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) t y V μ h ((2 * h + 1 : ℕ) : ℤ)
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at e
  exact e

/-- `(1/i)log(M(e^{iB}V)M(V)⁻¹)` at a bond in a direction which is not reflected is transported, for every `B`. -/
lemma unitLog_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (B : Form1 N n) :
    RetainedUnit.unitLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) (P.σ μ) h =
      RetainedUnit.unitLog V B y μ h := by
  unfold RetainedUnit.unitLog
  rw [← moveC_config, P.avgM_config t y (moveC V B) μ h hf, P.avgM_config t y V μ h hf]

/-- **`Q̃` at a bond in a direction which is not reflected is transported** (`unitLog_config`, the derivative through
the linear isomorphism `isoFormCLE`). -/
lemma Qt_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (B : Form1 N n) :
    RetainedUnit.Qt (P.config t V) (P.apply y + t) (P.σ μ) h (RetainedUnit.isoForm P t V B) =
      RetainedUnit.Qt V y μ h B := by
  have hfun : (fun B' => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (P.config t V) B') (P.apply y + t) (P.σ μ) h *
      (avgM (P.config t V) (P.apply y + t) (P.σ μ) h)⁻¹ : GLN) : Mat)) ∘ P.isoFormCLE t V =
      fun B => (1 / Complex.I : ℂ) • LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) := by
    funext B
    exact P.unitLog_config t y V μ h hf B
  have hd := (P.isoFormCLE t V).comp_right_fderiv (𝕜 := ℂ)
    (f := fun B' => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (P.config t V) B') (P.apply y + t) (P.σ μ) h *
      (avgM (P.config t V) (P.apply y + t) (P.σ μ) h)⁻¹ : GLN) : Mat)) (x := 0)
  rw [hfun, map_zero] at hd
  show ((((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B' => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC (P.config t V) B') (P.apply y + t) (P.σ μ) h *
        (avgM (P.config t V) (P.apply y + t) (P.σ μ) h)⁻¹ : GLN) : Mat)) 0) (RetainedUnit.isoForm P t V B) =
    ((((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) 0) B
  rw [hd]
  rfl

/-- `C̃` at a bond in a direction which is not reflected is transported. -/
lemma Ct_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (B : Form1 N n) :
    RetainedUnit.Ct (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) (P.σ μ) h =
      RetainedUnit.Ct V B y μ h := by
  unfold RetainedUnit.Ct
  rw [P.unitLog_config t y V μ h hf, P.Qt_config t y V μ h hf]

/-- `C̃^{(2)}` at a bond in a direction which is not reflected is transported (`fderiv2_of_eventuallyEq`). -/
lemma Ct2bil_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false)
    (B B' : Form1 N n) :
    RetainedUnit.Ct2bil (P.config t V) (RetainedUnit.isoForm P t V B) (RetainedUnit.isoForm P t V B')
        (P.apply y + t) (P.σ μ) h = RetainedUnit.Ct2bil V B B' y μ h := by
  unfold RetainedUnit.Ct2bil
  have h2 := fderiv2_of_eventuallyEq (f := fun B'' => RetainedUnit.Ct (P.config t V) B'' (P.apply y + t) (P.σ μ) h)
    (g := fun B'' => RetainedUnit.Ct V B'' y μ h) (P.isoFormCLE t V) (ContinuousLinearEquiv.refl ℂ _)
    (Filter.Eventually.of_forall (f := nhds (0 : Form1 N n)) fun B'' => P.Ct_config t y V μ h hf B'') B B'
  rw [isoFormCLE_apply, isoFormCLE_apply] at h2
  rw [h2]
  rfl

/-! ### The bonds in the reflected directions -/

/-- **The first end of the positive representative of `rc`** for a bond `c = (y, y + Le_μ)` with `ε_μ = -1`:
`rc = (Py + t, Py + t - Le_{σμ})` is the reversal of `(Py + t - Le_{σμ}, Py + t)`. -/
def cNeg (t y : Site n) (μ : Fin 4) (h : ℕ) : Site n := ofs (P.apply y + t) (Pi.single (P.σ μ) (-((2 * h + 1 : ℕ) : ℤ)))

/-- **The average of a bond in a reflected direction**: `M(rX)(c') = M(X)(c)⁻¹` for the positive representative
`c'` of `rc`, when the loops of `c'` at `rX` are within `¼` of `id` (`avgG_config`, `avgG_neg_log`). -/
lemma avgM_config_neg [NeZero n] (t y : Site n) (X : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t X).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ ≤ 1 / 4) :
    avgM (P.config t X) (P.cNeg t y μ h) (P.σ μ) h = (avgM X y μ h)⁻¹ := by
  rw [avgM_eq_avgG, avgM_eq_avgG]
  have e1 := P.avgG_config (fun _ => True) (fun W => LogM (W : Mat)) t y X μ h ((2 * h + 1 : ℕ) : ℤ)
  simp only [hf, ↓reduceIte] at e1
  have e2 := avgG_neg_log (P.config t X) (P.cNeg t y μ h) (P.σ μ) h hl
  rw [cNeg, ofs_neg_single] at e2
  rw [← e1, e2, inv_inv]
  rfl

/-- `X ↦ -Ad_gX` as a continuous linear equivalence. -/
def negAdEquiv (g : GLN) : Mat ≃L[ℂ] Mat := (RelativeAverage.adEquiv g).trans (ContinuousLinearEquiv.neg ℂ)

lemma negAdEquiv_apply (g : GLN) (X : Mat) : negAdEquiv g X = -Ad g X := rfl

/-- **`(1/i)log(M(e^{iB}V)M(V)⁻¹)` at a bond in a reflected direction**: near `B = 0`,
`unitLog_{rV}(B')(c') = -Ad_{M(V)(c)⁻¹}unitLog_V(B)(c)`, when the loops of `c'` at `rV` are within `¼` of `id`
strictly: near `0` the loops of `c'` at `r(e^{iB}V) = e^{iB'}rV` stay within `¼` and `M(e^{iB}V)(c)M(V)(c)⁻¹`
within `¼` of `id` (continuity of the averages, `avgM_analyticAt`, and of the inversion); then
`M(e^{iB}V)(c)⁻¹M(V)(c) = Ad_{M⁻¹}((M(e^{iB}V)(c)M(V)(c)⁻¹)⁻¹)` and `LogM_conj`, `LogM_inv`. -/
theorem unitLog_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) :
    ∀ᶠ B in nhds (0 : Form1 N n),
      RetainedUnit.unitLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
        -Ad (avgM V y μ h)⁻¹ (RetainedUnit.unitLog V B y μ h) := by
  -- the moved configurations of the reflected side, as a family in `B`
  have hfam : ∀ ν z, AnalyticAt ℂ (fun B : Form1 N n =>
      (((moveC (P.config t V) (P.isoFormL t V B)) ν z : GLN) : Mat)) 0 := fun ν z =>
    (moveC_analyticAt (P.config t V) (P.isoFormL t V 0) ν z).comp ((P.isoFormL t V).analyticAt 0)
  have hzero : moveC (P.config t V) (P.isoFormL t V 0) = P.config t V := by rw [map_zero, moveC_zero]
  -- the loops of `c'` stay within `¼`
  have hloops : ∀ᶠ B in nhds (0 : Form1 N n), ∀ x Γ Γ',
      ‖(((moveC (P.config t V) (P.isoFormL t V B)).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h)
        (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4 := by
    simp only [Filter.eventually_all]
    intro x Γ Γ'
    have hc := (hol_analyticAt (fun B : Form1 N n => moveC (P.config t V) (P.isoFormL t V B)) hfam
      (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ')).continuousAt
    refine ContinuousAt.eventually_lt (hc.sub continuousAt_const).norm continuousAt_const ?_
    simp only [hzero]
    exact hl x Γ Γ'
  -- the averages of `c'` are continuous at `0`, as is their inverse
  have hA : ContinuousAt (fun B : Form1 N n =>
      ((avgM (moveC (P.config t V) (P.isoFormL t V B)) (P.cNeg t y μ h) (P.σ μ) h : GLN) : Mat)) 0 :=
    (avgM_analyticAt (fun B : Form1 N n => moveC (P.config t V) (P.isoFormL t V B)) hfam (P.cNeg t y μ h) (P.σ μ) h
      (fun x Γ Γ' => by rw [hzero]; exact (hl x Γ Γ').trans (by norm_num))).continuousAt
  set A₀ : GLN := avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h with hA₀
  have hA0 : avgM (moveC (P.config t V) (P.isoFormL t V 0)) (P.cNeg t y μ h) (P.σ μ) h = A₀ := by rw [hzero]
  have hinv : ContinuousAt (fun B : Form1 N n => Ring.inverse
      ((avgM (moveC (P.config t V) (P.isoFormL t V B)) (P.cNeg t y μ h) (P.σ μ) h : GLN) : Mat)) 0 := by
    exact ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt A₀) hA (by rw [hA0])
  have hW : ∀ᶠ B in nhds (0 : Form1 N n), ‖Ring.inverse
      ((avgM (moveC (P.config t V) (P.isoFormL t V B)) (P.cNeg t y μ h) (P.σ μ) h : GLN) : Mat) *
        (A₀ : Mat) - 1‖ < 1 / 4 := by
    refine ContinuousAt.eventually_lt ((hinv.mul continuousAt_const).sub continuousAt_const).norm
      continuousAt_const ?_
    simp only [hA0, Ring.inverse_unit, Units.inv_mul, sub_self, norm_zero]
    norm_num
  have hM0 : A₀ = (avgM V y μ h)⁻¹ := P.avgM_config_neg t y V μ h hf fun x Γ Γ' => (hl x Γ Γ').le
  filter_upwards [hloops, hW] with B hB hWB
  rw [isoFormL_apply, ← moveC_config] at hB hWB
  have hMB := P.avgM_config_neg t y (moveC V B) μ h hf fun x Γ Γ' => (hB x Γ Γ').le
  rw [hMB, hM0, Ring.inverse_unit, inv_inv] at hWB
  -- `W = M(e^{iB}V)(c)M(V)(c)⁻¹` is within `¼` of `id`
  have hW' : ‖((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
    rw [Units.val_mul]
    exact hWB.le
  have key : (((avgM (moveC V B) y μ h)⁻¹ * avgM V y μ h : GLN) : Mat) =
      Ad (avgM V y μ h)⁻¹ ((((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹)⁻¹ : GLN)) : Mat) := by
    generalize avgM (moveC V B) y μ h = a
    generalize avgM V y μ h = b
    rw [Ad, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (by group)
  unfold RetainedUnit.unitLog
  rw [← moveC_config, hMB, ← hA₀, hM0, inv_inv, key, LogM_conj, LogM_inv hW', Ad_neg, smul_neg, ← Ad_smul]

/-- **`Q̃` at a bond in a reflected direction**: `Q̃_{rV}(c')B' = -Ad_{M(V)(c)⁻¹}Q̃_V(c)B` (`unitLog_config_neg`, the
derivatives through `isoFormCLE` and `negAdEquiv`). -/
lemma Qt_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) (B : Form1 N n) :
    RetainedUnit.Qt (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (RetainedUnit.isoForm P t V B) =
      -Ad (avgM V y μ h)⁻¹ (RetainedUnit.Qt V y μ h B) := by
  have hev : (fun B' => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (P.config t V) B') (P.cNeg t y μ h) (P.σ μ) h *
      (avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h)⁻¹ : GLN) : Mat)) ∘ P.isoFormCLE t V =ᶠ[nhds 0]
      negAdEquiv (avgM V y μ h)⁻¹ ∘ fun B => (1 / Complex.I : ℂ) •
        LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) := by
    filter_upwards [P.unitLog_config_neg t y V μ h hf hl] with B hB
    exact hB
  have h1 := (P.isoFormCLE t V).comp_right_fderiv (𝕜 := ℂ)
    (f := fun B' => (1 / Complex.I : ℂ) • LogM ((avgM (moveC (P.config t V) B') (P.cNeg t y μ h) (P.σ μ) h *
      (avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h)⁻¹ : GLN) : Mat)) (x := 0)
  have h2 := (negAdEquiv (avgM V y μ h)⁻¹).comp_fderiv (𝕜 := ℂ)
    (f := fun B => (1 / Complex.I : ℂ) • LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) (x := 0)
  rw [map_zero] at h1
  have e := congrArg (fun F : Form1 N n →L[ℂ] Mat => F B) (h1.symm.trans (hev.fderiv_eq.trans h2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, isoFormCLE_apply,
    negAdEquiv_apply] at e
  show ((((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B' => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC (P.config t V) B') (P.cNeg t y μ h) (P.σ μ) h *
        (avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h)⁻¹ : GLN) : Mat)) 0) (RetainedUnit.isoForm P t V B) =
    -Ad (avgM V y μ h)⁻¹ (((((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) 0) B)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, e, Ad_smul, smul_neg]

/-- `C̃` at a bond in a reflected direction, near `B = 0`. -/
lemma Ct_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) :
    ∀ᶠ B in nhds (0 : Form1 N n),
      RetainedUnit.Ct (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
        -Ad (avgM V y μ h)⁻¹ (RetainedUnit.Ct V B y μ h) := by
  filter_upwards [P.unitLog_config_neg t y V μ h hf hl] with B hB
  unfold RetainedUnit.Ct
  rw [hB, P.Qt_config_neg t y V μ h hf hl, Ad_sub, Ad_smul, smul_neg, sub_neg_eq_add, neg_sub, sub_eq_neg_add]

/-- `C̃^{(2)}` at a bond in a reflected direction: `C̃^{(2)}_{rV}(c')(B'₁, B'₂) = -Ad_{M(V)(c)⁻¹}C̃^{(2)}_V(c)(B₁, B₂)`
(`fderiv2_of_eventuallyEq`). -/
lemma Ct2bil_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) (B B' : Form1 N n) :
    RetainedUnit.Ct2bil (P.config t V) (RetainedUnit.isoForm P t V B) (RetainedUnit.isoForm P t V B')
        (P.cNeg t y μ h) (P.σ μ) h = -Ad (avgM V y μ h)⁻¹ (RetainedUnit.Ct2bil V B B' y μ h) := by
  unfold RetainedUnit.Ct2bil
  have h2 := fderiv2_of_eventuallyEq
    (f := fun B'' => RetainedUnit.Ct (P.config t V) B'' (P.cNeg t y μ h) (P.σ μ) h)
    (g := fun B'' => RetainedUnit.Ct V B'' y μ h) (P.isoFormCLE t V) (negAdEquiv (avgM V y μ h)⁻¹)
    (P.Ct_config_neg t y V μ h hf hl) B B'
  rw [isoFormCLE_apply, isoFormCLE_apply, negAdEquiv_apply] at h2
  rw [h2, Ad_smul, smul_neg]

/-! ### The central bonds, `q_c` and `(Lq_c)⁻¹` -/

lemma inv_eq_iff' [NeZero n] (w z : Site n) : P.inv w = z ↔ w = P.apply z :=
  ⟨fun e => by rw [← e, apply_inv'], fun e => by rw [e, inv_apply']⟩

/-- `P(y + m) = Py + Pm` for integer offsets. -/
lemma apply_ofs [NeZero n] (y : Site n) (m : Fin 4 → ℤ) : P.apply (ofs y m) = ofs (P.apply y) (P.intP m) := by
  funext ν
  simp only [apply, ofs, intP, sgn, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

lemma intP_single (μ : Fin 4) (k : ℤ) :
    P.intP (Pi.single μ k) = Pi.single (P.σ μ) (if P.neg μ then -k else k) := by
  funext ν
  by_cases hν : ν = P.σ μ
  · subst hν
    simp only [intP, Equiv.symm_apply_apply, Pi.single_eq_same]
  · have h1 : P.σ.symm ν ≠ μ := fun e => hν (by rw [← e, Equiv.apply_symm_apply])
    simp only [intP, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hν, neg_zero, ite_self]

lemma ofs_add_right [NeZero n] (a t : Site n) (m : Fin 4 → ℤ) : ofs (a + t) m = ofs a m + t := by
  unfold ofs; abel

/-- The transport of a form supported on a bond in a direction which is not reflected. -/
lemma isoForm_deltaB_pos [NeZero n] (t : Site n) (V : Config N n) (b : Fin 4 × Site n) (hf : P.neg b.1 = false)
    (Z : Mat) :
    RetainedUnit.isoForm P t V (RetainedUnit.deltaB b Z) = RetainedUnit.deltaB (P.σ b.1, P.apply b.2 + t) Z := by
  funext ν y
  simp only [RetainedUnit.isoForm, form, RetainedUnit.deltaB_apply]
  by_cases hν : ν = P.σ b.1
  · subst hν
    simp only [Equiv.symm_apply_apply, hf, Bool.false_eq_true, ↓reduceIte, true_and, inv_eq_iff',
      sub_eq_iff_eq_add]
  · have h1 : P.σ.symm ν ≠ b.1 := fun e => hν (by rw [← e, Equiv.apply_symm_apply])
    simp only [h1, hν, false_and, ↓reduceIte]
    split_ifs <;> simp [Ad]

/-- The transport of a form supported on a bond `b` in a reflected direction: the value `-Ad_{V(b)⁻¹}Z` on the
positive representative `(Pb₋ + t - e_{σμ}, σμ)` of `rb`. -/
lemma isoForm_deltaB_neg [NeZero n] (t : Site n) (V : Config N n) (b : Fin 4 × Site n) (hf : P.neg b.1 = true)
    (Z : Mat) :
    RetainedUnit.isoForm P t V (RetainedUnit.deltaB b Z) =
      RetainedUnit.deltaB (P.σ b.1, P.apply b.2 + t - unit n (P.σ b.1)) (-Ad (V b.1 b.2)⁻¹ Z) := by
  funext ν y
  simp only [RetainedUnit.isoForm, form, RetainedUnit.deltaB_apply]
  by_cases hν : ν = P.σ b.1
  · subst hν
    have hc : (P.inv (y - t + unit n (P.σ b.1)) = b.2) ↔ (y = P.apply b.2 + t - unit n (P.σ b.1)) := by
      rw [inv_eq_iff']
      exact ⟨fun e => by rw [← e]; abel, fun e => by rw [e]; abel⟩
    simp only [Equiv.symm_apply_apply, hf, ↓reduceIte, true_and, hc]
    split_ifs with h2
    · subst h2
      have hw : P.inv (P.apply b.2 + t - unit n (P.σ b.1) - t + unit n (P.σ b.1)) = b.2 := by
        rw [show P.apply b.2 + t - unit n (P.σ b.1) - t + unit n (P.σ b.1) = P.apply b.2 by abel, inv_apply']
      rw [hw]
    · simp [Ad]
  · have h1 : P.σ.symm ν ≠ b.1 := fun e => hν (by rw [← e, Equiv.apply_symm_apply])
    simp only [h1, hν, false_and, ↓reduceIte]
    split_ifs <;> simp [Ad]

/-- The central bond of `rc` in a direction which is not reflected is the image of that of `c`. -/
lemma bZero_config [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false) :
    RetainedUnit.bZero (P.apply y + t) (P.σ μ) h =
      (P.σ (RetainedUnit.bZero y μ h).1, P.apply (RetainedUnit.bZero y μ h).2 + t) := by
  simp only [RetainedUnit.bZero, apply_ofs, intP_single, hf, Bool.false_eq_true, ↓reduceIte, ofs_add_right]

/-- The central bond of the positive representative `c'` of `rc` in a reflected direction is the positive
representative of the image of that of `c`. -/
lemma bZero_config_neg [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true) :
    RetainedUnit.bZero (P.cNeg t y μ h) (P.σ μ) h =
      (P.σ (RetainedUnit.bZero y μ h).1, P.apply (RetainedUnit.bZero y μ h).2 + t - unit n (P.σ μ)) := by
  simp only [RetainedUnit.bZero, cNeg, apply_ofs, intP_single, hf, ↓reduceIte, Prod.mk.injEq, true_and]
  funext ν
  simp only [ofs, Pi.add_apply, Pi.sub_apply, unit, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

/-- `q_c` at a bond in a direction which is not reflected is transported. -/
lemma qc_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false) (Z : Mat) :
    RetainedUnit.qc (P.config t V) (P.apply y + t) (P.σ μ) h Z = RetainedUnit.qc V y μ h Z := by
  unfold RetainedUnit.qc
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, P.bZero_config t y μ h hf,
    ← P.isoForm_deltaB_pos t V _ hf, P.Qt_config t y V μ h hf]

/-- `q_c` at a bond in a reflected direction: `q_{c'}(rV)(-Ad_{V(b₀)⁻¹}Z) = -Ad_{M(V)(c)⁻¹}q_c(V)Z`. -/
lemma qc_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) (Z : Mat) :
    RetainedUnit.qc (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (-Ad (V μ (RetainedUnit.bZero y μ h).2)⁻¹ Z) =
      -Ad (avgM V y μ h)⁻¹ (RetainedUnit.qc V y μ h Z) := by
  unfold RetainedUnit.qc
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, P.bZero_config_neg t y μ h hf]
  have e := P.isoForm_deltaB_neg t V (RetainedUnit.bZero y μ h) hf Z
  simp only [RetainedUnit.bZero] at e ⊢
  rw [← e, P.Qt_config_neg t y V μ h hf hl]

/-- `X ↦ -Ad_gX` as a continuous linear map. -/
def negAdL (g : GLN) : Mat →L[ℂ] Mat := (negAdEquiv g : Mat →L[ℂ] Mat)

lemma negAdL_apply (g : GLN) (X : Mat) : negAdL g X = -Ad g X := rfl

lemma negAdL_mul_inv (g : GLN) : negAdL g * negAdL g⁻¹ = 1 := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp only [ContinuousLinearMap.mul_apply, negAdL_apply, Ad_neg, neg_neg, ContinuousLinearMap.one_apply]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma negAdL_inv_mul (g : GLN) : negAdL g⁻¹ * negAdL g = 1 := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp only [ContinuousLinearMap.mul_apply, negAdL_apply, Ad_neg, neg_neg, ContinuousLinearMap.one_apply]
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

/-- `(Lq_c)⁻¹` at a bond in a direction which is not reflected is transported. -/
lemma qinv_config [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = false) :
    Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc (P.config t V) (P.apply y + t) (P.σ μ) h) =
      Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc V y μ h) := by
  rw [show RetainedUnit.qc (P.config t V) (P.apply y + t) (P.σ μ) h = RetainedUnit.qc V y μ h from
    ContinuousLinearMap.ext fun Z => P.qc_config t y V μ h hf Z]

/-- **`(Lq_c)⁻¹` at a bond in a reflected direction**:
`(Lq_{c'}(rV))⁻¹(-Ad_{M(V)(c)⁻¹}D) = -Ad_{V(b₀)⁻¹}(Lq_c(V))⁻¹D` (`ring_inverse_mul_mul`). -/
lemma qinv_config_neg [NeZero n] (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ) (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', ‖(((P.config t V).hol (lpath (P.cNeg t y μ h) (P.σ μ) (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
      GLN) : Mat) - 1‖ < 1 / 4) (D : Mat) :
    Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc (P.config t V) (P.cNeg t y μ h) (P.σ μ) h)
        (-Ad (avgM V y μ h)⁻¹ D) =
      -Ad (V μ (RetainedUnit.bZero y μ h).2)⁻¹ (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc V y μ h) D) := by
  have hq : ((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc (P.config t V) (P.cNeg t y μ h) (P.σ μ) h =
      negAdL (avgM V y μ h)⁻¹ * (((2 * h + 1 : ℕ) : ℂ) • RetainedUnit.qc V y μ h) *
        negAdL (V μ (RetainedUnit.bZero y μ h).2) := by
    refine ContinuousLinearMap.ext fun Z => ?_
    have e := P.qc_config_neg t y V μ h hf hl (-Ad (V μ (RetainedUnit.bZero y μ h).2) Z)
    rw [Ad_neg, neg_neg, ← Ad_mul, inv_mul_cancel, Ad_one] at e
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, negAdL_apply, e, Ad_smul, Ad_neg,
      smul_neg, map_neg]
  rw [hq, RetainedUnit.ring_inverse_mul_mul _ _ _ _ _ (negAdL_inv_mul (avgM V y μ h))
    (negAdL_mul_inv (avgM V y μ h)) (negAdL_mul_inv (V μ (RetainedUnit.bZero y μ h).2))
    (negAdL_inv_mul (V μ (RetainedUnit.bZero y μ h).2))]
  simp only [ContinuousLinearMap.mul_apply, negAdL_apply, Ad_neg, neg_neg]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

end SignedPerm
end RetainedSmallField

/-! ### The geometry: the points of the lattices on the torus -/

namespace Lattices

variable {L k m N : ℕ} [NeZero N]

lemma emb_coord_add (hL : 0 < L) (hN : N = 2 * L ^ (m + k)) (u v : ZMod N) :
    ((((u + v).val : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) =
      (((u.val : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) + (((v.val : ℝ) * eta L k : ℝ) : AddCircle (ellT L m)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_add, ← AddCircle.coe_sub, ← add_mul, ← sub_mul]
  have e : (((u + v).val : ℝ) - ((u.val : ℝ) + v.val)) = ((((u + v).val : ℤ) - u.val - v.val : ℤ) : ℝ) := by
    push_cast; ring
  rw [e, coe_mul_eq_zero_iff (eta_pos hL) (ellT_eq_N hL hN), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp

/-- `emb` is additive. -/
lemma emb_add (hL : 0 < L) (hN : N = 2 * L ^ (m + k)) (x y : Blocks.Pt N) :
    emb L k m (x + y) = emb L k m x + emb L k m y := by
  funext ν
  exact emb_coord_add hL hN (x ν) (y ν)

lemma emb_neg (hL : 0 < L) (hN : N = 2 * L ^ (m + k)) (x : Blocks.Pt N) : emb L k m (-x) = -emb L k m x := by
  have h := emb_add hL hN (-x) x
  rw [neg_add_cancel] at h
  have h0 : emb L k m (0 : Blocks.Pt N) = 0 := by funext ν; simp [emb]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Lattices

namespace RetainedSmallField
namespace SignedPerm

variable (P : SignedPerm) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `emb` intertwines `P` on the sites with `P` on the torus. -/
lemma emb_applyP {L k m N : ℕ} [NeZero N] (hL : 0 < L) (hN : N = 2 * L ^ (m + k)) (x : Blocks.Pt N) :
    Lattices.emb L k m (P.apply x) = P.applyT (Lattices.emb L k m x) := by
  funext ν
  have hneg := congrFun (Lattices.emb_neg hL hN (fun _ => x (P.σ.symm ν))) ν
  simp only [Lattices.emb, Pi.neg_apply] at hneg
  simp only [apply, applyT, sgn, Lattices.emb]
  split_ifs
  · rw [neg_one_mul]
    exact hneg
  · rw [one_mul]

open Lattices SequenceAverages MultiscaleAverages in
/-- **The isometry on the points of the level `j`**: `levelPoint(Px + c) = P·levelPoint(x) + levelPoint(c)`. -/
lemma levelPoint_config (S : SeqDom) (j : ℕ) (x c : Site (nn (hS S) S.mT S.k j)) :
    RetainedGauge.levelPoint S j (P.apply x + c) =
      P.applyT (RetainedGauge.levelPoint S j x) + RetainedGauge.levelPoint S j c := by
  have hN : nn (hS S) S.mT S.k j = 2 * S.L ^ (S.mT + (S.k - j)) := by
    unfold nn; rw [← L_eq]
  unfold RetainedGauge.levelPoint
  rw [Lattices.emb_add S.Lpos hN, P.emb_applyP S.Lpos hN]

section Levels

open Lattices SequenceAverages MultiscaleAverages RetainedGauge RelativeAverage AverageHolo LatticePaths

lemma TL_anti (S : SeqDom) {i j : ℕ} (hij : i ≤ j) : S.TL j ⊆ S.TL i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (T_subset _).trans ih

/-- **The translation of the level `j`** of an isometry with the translation `t`: the site `crd_j(t)`. -/
def levelTrans (S : SeqDom) (j : ℕ) (t : Site (SequenceAverages.N0 S)) : Site (nn (hS S) S.mT S.k j) := crd S j (S.ef t)

lemma levelPoint_levelTrans (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL J) : levelPoint S j (levelTrans S j t) = S.ef t :=
  levelPoint_crd S (hj.trans hJ) (TL_anti S hj ht)

/-- The isometry on the points of the level `j`, for a translation by a point of `T^{(J)}`, `j ≤ J`. -/
lemma levelPoint_iso (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL J)
    (x : Site (nn (hS S) S.mT S.k j)) :
    levelPoint S j (P.apply x + levelTrans S j t) = P.applyT (levelPoint S j x) + S.ef t := by
  rw [P.levelPoint_config, levelPoint_levelTrans S hj hJ t ht]

lemma levelPoint_injective (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) : Function.Injective (levelPoint S j) :=
  fun x y e => by
    rw [← RetainedInteriorStraddling.levelCoordinates S hj x, e, RetainedInteriorStraddling.levelCoordinates S hj y]

/-- `L t_{j+1} = t_j`. -/
lemma up_levelTrans (S : SeqDom) {j J : ℕ} (hj : j < J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL J) :
    up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t := by
  apply levelPoint_injective S (by omega)
  rw [levelPoint_up S (by omega), levelPoint_levelTrans S (by omega) hJ t ht, levelPoint_levelTrans S hj.le hJ t ht]

/-- The isometry of the level `j + 1` lifted to the level `j`: `L(Py + t_{j+1}) = P(Ly) + t_j`. -/
lemma up_iso (S : SeqDom) {j J : ℕ} (hj : j < J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL J)
    (y : Site (nn (hS S) S.mT S.k (j + 1))) :
    up (hS S) S.mT S.k j (P.apply y + levelTrans S (j + 1) t) =
      P.apply (up (hS S) S.mT S.k j y) + levelTrans S j t := by
  rw [LevelsBridge.up_add (hS S) S.mT S.k j (by omega), P.up_applyP (hS S) S.mT S.k j (by omega),
    up_levelTrans S hj hJ t ht]

/-- **The domains are preserved**: `levelPoint(rx) ∈ Ω_i ↔ levelPoint(x) ∈ Ω_i`. -/
lemma levelPoint_iso_mem (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL J) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (i : ℕ)
    (x : Site (nn (hS S) S.mT S.k j)) :
    levelPoint S j (P.apply x + levelTrans S j t) ∈ S.Ω i ↔ levelPoint S j x ∈ S.Ω i := by
  rw [P.levelPoint_iso S hj hJ t ht]
  exact (hΩ i _).symm

lemma levelPoint_iso_Γ (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL J) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (x : Site (nn (hS S) S.mT S.k j)) :
    levelPoint S j (P.apply x + levelTrans S j t) ∈ S.Γ j ↔ levelPoint S j x ∈ S.Γ j := by
  simp only [SeqDom.Γ, Set.mem_diff, Set.mem_inter_iff, P.levelPoint_iso_mem S hj hJ t ht hΩ,
    levelPoint_mem_lattice S (hj.trans hJ), and_true]

/-- The isometry of the sites of a level as an equivalence. -/
def siteEquiv {n : ℕ} [NeZero n] (t : Site n) : Site n ≃ Site n where
  toFun x := P.apply x + t
  invFun w := P.inv (w - t)
  left_inv x := by simp only [add_sub_cancel_right, inv_apply']
  right_inv w := by simp only [apply_inv', sub_add_cancel]

/-- The inverse of `ptsP`. -/
def ptsInv {h : ℕ} (x : BlockPaths.Pts h) : BlockPaths.Pts h :=
  fun μ => if P.neg μ then Fin.rev (x (P.σ μ)) else x (P.σ μ)

/-- The image of the points of a block as an equivalence. -/
def ptsEquiv (h : ℕ) : BlockPaths.Pts h ≃ BlockPaths.Pts h where
  toFun := P.ptsP
  invFun := P.ptsInv
  left_inv x := by
    funext μ
    simp only [ptsInv, ptsP, Equiv.symm_apply_apply]
    split_ifs <;> simp
  right_inv x := by
    funext ν
    simp only [ptsInv, ptsP, Equiv.apply_symm_apply]
    split_ifs <;> simp

lemma offP_ptsP_ne_zero {h : ℕ} (x : BlockPaths.Pts h) :
    BlockPaths.offP h (P.ptsP x) ≠ 0 ↔ BlockPaths.offP h x ≠ 0 := by
  rw [offP_ptsP]
  constructor
  · intro hx e
    exact hx (by rw [e]; funext ν; simp [intP])
  · intro hx e
    apply hx
    funext μ
    have := congrFun e (P.σ μ)
    simp only [intP, Equiv.symm_apply_apply, Pi.zero_apply] at this
    split_ifs at this
    · simpa using this
    · exact this

/-- **`𝐆^{(2)}` is invariant under the isometries**: `𝐆^{(2)}_{rV}(B'₁, B'₂) = 𝐆^{(2)}_V(B₁, B₂)` for the transports `B'_i`
of `B_i` at `V`, when the transports from the centres of the blocks of `Γ_{n+1}` are good at `V` and at `rV`: the sites
of `Γ_{n+1}` and the points of the blocks are permuted (`levelPoint_iso_Γ`, `ptsEquiv`, `offP_ptsP_ne_zero`),
`L(ry) = P(Ly) + t_n` (`up_iso`), and `B̃` is transported (`Btil_config`). -/
theorem G2bil_config (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n))
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (P.config (levelTrans S n t) V) (P.apply (up (hS S) S.mT S.k n y) + levelTrans S n t) (hS S))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.G2bil S n (P.config (levelTrans S n t) V) (RetainedUnit.isoForm P (levelTrans S n t) V B)
        (RetainedUnit.isoForm P (levelTrans S n t) V B') = RetainedUnit.G2bil S n V B B' := by
  classical
  unfold RetainedUnit.G2bil
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv (P.siteEquiv (levelTrans S (n + 1) t)) _ _ fun y => ?_).symm
  by_cases hy : levelPoint S (n + 1) y ∈ S.Γ (n + 1)
  · have hy' : levelPoint S (n + 1) ((P.siteEquiv (levelTrans S (n + 1) t)) y) ∈ S.Γ (n + 1) :=
      (P.levelPoint_iso_Γ S le_rfl hn t ht hΩ y).2 hy
    rw [if_pos hy, if_pos hy', Finset.sum_filter, Finset.sum_filter]
    simp only [siteEquiv, Equiv.coe_fn_mk]
    rw [P.up_iso S (Nat.lt_succ_self n) hn t ht y]
    refine Fintype.sum_equiv (P.ptsEquiv (hS S)) _ _ fun x => ?_
    by_cases hx : BlockPaths.offP (hS S) x ≠ 0
    · have hx' : BlockPaths.offP (hS S) ((P.ptsEquiv (hS S)) x) ≠ 0 := (P.offP_ptsP_ne_zero x).2 hx
      rw [if_pos hx, if_pos hx']
      simp only [ptsEquiv, Equiv.coe_fn_mk]
      rw [P.Btil_config _ _ V _ x (hg y hy).1 (hg y hy).2 B, P.Btil_config _ _ V _ x (hg y hy).1 (hg y hy).2 B']
    · have hx' : ¬ BlockPaths.offP (hS S) ((P.ptsEquiv (hS S)) x) ≠ 0 := fun h => hx ((P.offP_ptsP_ne_zero x).1 h)
      rw [if_neg hx, if_neg hx']
  · have hy' : ¬ levelPoint S (n + 1) ((P.siteEquiv (levelTrans S (n + 1) t)) y) ∈ S.Γ (n + 1) :=
      fun h => hy ((P.levelPoint_iso_Γ S le_rfl hn t ht hΩ y).1 h)
    rw [if_neg hy, if_neg hy']

/-! ### The positive bonds under the isometries -/

lemma apply_add {n : ℕ} (x y : Site n) : P.apply (x + y) = P.apply x + P.apply y := by
  funext ν; simp only [apply, Pi.add_apply]; ring

lemma apply_unit {n : ℕ} (μ : Fin 4) :
    P.apply (unit n μ) = if P.neg μ then -unit n (P.σ μ) else unit n (P.σ μ) := by
  funext ν
  by_cases hν : ν = P.σ μ
  · subst hν
    simp only [apply, sgn, unit, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one]
    split_ifs <;> simp
  · have h1 : P.σ.symm ν ≠ μ := fun e => hν (by rw [← e, Equiv.apply_symm_apply])
    simp only [apply, unit, Pi.single_eq_of_ne h1, mul_zero]
    split_ifs <;> simp [Pi.single_eq_of_ne hν]

/-- **The image of a positive bond** under `r = (P, t)`, as a positive bond: `(σμ, Pz + t)`, or the positive
representative `(σμ, Pz + t - e_{σμ})` of the reversed image if `ε_μ = -1`. -/
def bondImg {n : ℕ} (t : Site n) (b : Fin 4 × Site n) : Fin 4 × Site n :=
  if P.neg b.1 then (P.σ b.1, P.apply b.2 + t - unit n (P.σ b.1)) else (P.σ b.1, P.apply b.2 + t)

/-- The inverse of `bondImg`. -/
def bondInv {n : ℕ} [NeZero n] (t : Site n) (b : Fin 4 × Site n) : Fin 4 × Site n :=
  if P.neg (P.σ.symm b.1) then (P.σ.symm b.1, P.inv (b.2 + unit n b.1 - t)) else (P.σ.symm b.1, P.inv (b.2 - t))

/-- The images of the positive bonds as an equivalence. -/
def bondEquiv {n : ℕ} [NeZero n] (t : Site n) : (Fin 4 × Site n) ≃ (Fin 4 × Site n) where
  toFun := P.bondImg t
  invFun := P.bondInv t
  left_inv b := by
    obtain ⟨μ, z⟩ := b
    by_cases hf : P.neg μ = true
    · simp only [bondImg, bondInv, hf, ↓reduceIte, Equiv.symm_apply_apply, sub_add_cancel, add_sub_cancel_right,
        inv_apply']
    · simp only [bondImg, bondInv, hf, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, add_sub_cancel_right,
        inv_apply']
  right_inv b := by
    obtain ⟨ν, w⟩ := b
    by_cases hf : P.neg (P.σ.symm ν) = true
    · simp only [bondImg, bondInv, hf, ↓reduceIte, Equiv.apply_symm_apply, apply_inv', Prod.mk.injEq, true_and]
      abel
    · simp only [bondImg, bondInv, hf, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply, apply_inv',
        sub_add_cancel]

/-- The ends of the image of a bond are the images of its ends (in the reversed order if `ε_μ = -1`). -/
lemma bondImg_ends {n : ℕ} (t : Site n) (b : Fin 4 × Site n) :
    ((P.bondImg t b).2 = P.apply b.2 + t ∧ (P.bondImg t b).2 + unit n (P.bondImg t b).1 = P.apply (b.2 + unit n b.1) + t) ∨
    ((P.bondImg t b).2 = P.apply (b.2 + unit n b.1) + t ∧ (P.bondImg t b).2 + unit n (P.bondImg t b).1 = P.apply b.2 + t) := by
  obtain ⟨μ, z⟩ := b
  by_cases hf : P.neg μ = true
  · right
    simp only [bondImg, hf, ↓reduceIte, apply_add, apply_unit]
    constructor <;> abel
  · left
    simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, apply_add, apply_unit]
    constructor <;> first | trivial | abel

/-- A set of positive bonds defined by a condition on the points of their ends is preserved by `r` when the
condition is. -/
lemma ends_iso {n : ℕ} (t : Site n) (Q : Site n → Prop) (hQ : ∀ x, Q (P.apply x + t) ↔ Q x) (b : Fin 4 × Site n) :
    (Q (P.bondImg t b).2 ∨ Q ((P.bondImg t b).2 + unit n (P.bondImg t b).1)) ↔ (Q b.2 ∨ Q (b.2 + unit n b.1)) := by
  rcases P.bondImg_ends t b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1, hQ, hQ]
  · rw [h2, h1, hQ, hQ, or_comm]

/-- **`𝖼(𝒪)` is preserved**. -/
lemma cO_iso (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    P.bondImg (levelTrans S (n + 1) t) c ∈ RetainedUnit.cO S n ↔ c ∈ RetainedUnit.cO S n :=
  P.ends_iso _ (fun x => levelPoint S (n + 1) x ∈ RetainedUnit.stepO S n)
    (fun x => P.levelPoint_iso_mem S le_rfl hn t ht hΩ (n + 1) x) c

/-- **`𝖻(𝒪)` is preserved**. -/
lemma bO_iso (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL (n + 1))
    (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    P.bondImg (levelTrans S n t) b ∈ RetainedUnit.bO S n ↔ b ∈ RetainedUnit.bO S n :=
  P.ends_iso _ (fun x => levelPoint S n x ∈ RetainedUnit.stepO S n)
    (fun x => P.levelPoint_iso_mem S (Nat.le_succ n) hn t ht hΩ (n + 1) x) b

/-- The centre of the first block of the image of a coarse bond. -/
lemma cm_bondImg (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL (n + 1))
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    RetainedUnit.cm (hS S) S.mT S.k n (P.bondImg (levelTrans S (n + 1) t) c) =
      if P.neg c.1 then P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)
      else P.apply (RetainedUnit.cm (hS S) S.mT S.k n c) + levelTrans S n t := by
  obtain ⟨μ, y⟩ := c
  by_cases hf : P.neg μ = true
  · simp only [bondImg, hf, ↓reduceIte, RetainedUnit.cm, cNeg]
    rw [sub_eq_add_neg, LevelsBridge.up_add (hS S) S.mT S.k n (by omega), P.up_iso S (Nat.lt_succ_self n) hn t ht y,
      up_neg' (hS S) S.mT S.k n (by omega), RetainedUnit.up_unit, AverageHolo.ofs_single, ← sub_eq_add_neg]
    rw [neg_smul, ← sub_eq_add_neg, natCast_zsmul]
  · simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, RetainedUnit.cm]
    exact P.up_iso S (Nat.lt_succ_self n) hn t ht y

/-- The central bond of the image of a coarse bond is the image of its central bond. -/
lemma cb_bondImg (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S)) (ht : S.ef t ∈ S.TL (n + 1))
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    RetainedUnit.cb (hS S) S.mT S.k n (P.bondImg (levelTrans S (n + 1) t) c) =
      P.bondImg (levelTrans S n t) (RetainedUnit.cb (hS S) S.mT S.k n c) := by
  have hcm := P.cm_bondImg S hn t ht c
  obtain ⟨μ, y⟩ := c
  by_cases hf : P.neg μ = true
  · simp only [hf, ↓reduceIte] at hcm
    show RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n (P.bondImg (levelTrans S (n + 1) t) (μ, y)))
        (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 (hS S) = P.bondImg (levelTrans S n t)
          (RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n (μ, y)) μ (hS S))
    rw [hcm, show (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 = P.σ μ by simp [bondImg, hf],
      P.bZero_config_neg _ _ μ _ hf]
    simp [bondImg, RetainedUnit.bZero, hf]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcm
    show RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n (P.bondImg (levelTrans S (n + 1) t) (μ, y)))
        (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 (hS S) = P.bondImg (levelTrans S n t)
          (RetainedUnit.bZero (RetainedUnit.cm (hS S) S.mT S.k n (μ, y)) μ (hS S))
    have hf' : P.neg μ = false := by simpa using hf
    rw [hcm, show (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 = P.σ μ by simp [bondImg, hf],
      P.bZero_config _ _ μ _ hf']
    simp [bondImg, RetainedUnit.bZero, hf]

/-- The transport of a form supported on one bond. -/
lemma isoForm_deltaB {n : ℕ} [NeZero n] (t : Site n) (V : Config N n) (b : Fin 4 × Site n) (Z : Mat) :
    RetainedUnit.isoForm P t V (RetainedUnit.deltaB b Z) =
      RetainedUnit.deltaB (P.bondImg t b) (if P.neg b.1 then -Ad (V b.1 b.2)⁻¹ Z else Z) := by
  by_cases hf : P.neg b.1 = true
  · rw [P.isoForm_deltaB_neg t V b hf Z]
    simp only [bondImg, hf, ↓reduceIte]
  · have hf' : P.neg b.1 = false := by simpa using hf
    rw [P.isoForm_deltaB_pos t V b hf' Z]
    simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte]

/-- **`h` read from `V` is transported**: `h_{rV}(D') = isoForm(h_V(D))` for coarse data `D'` with `D'(rc) = D(c)`,
or `-Ad_{M(V)(c)⁻¹}D(c)` if the direction of `c` is reflected, at the bonds `c` of `𝖼(𝒪)`; the sum over `𝖼(𝒪)` is
reindexed (`bondEquiv`, `cO_iso`), the central bonds are transported (`cb_bondImg`, `isoForm_deltaB`), and so is
`(Lq_c)⁻¹` (`qinv_config`, `qinv_config_neg`). -/
theorem hmapV_config (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n)) (D D' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat)
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) V).hol (lpath (P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c)
        c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S)) (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) -
          1‖ < 1 / 4)
    (hD : ∀ c ∈ RetainedUnit.cO S n, D' (P.bondImg (levelTrans S (n + 1) t) c) =
      if P.neg c.1 then -Ad (avgM V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹ (D c) else D c) :
    RetainedUnit.hmapV S n (P.config (levelTrans S n t) V) D' =
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.hmapV S n V D) := by
  classical
  unfold RetainedUnit.hmapV
  rw [← isoFormL_apply, map_sum]
  simp only [isoFormL_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv (P.bondEquiv (levelTrans S (n + 1) t)) _ _ fun c => ?_).symm
  by_cases hc : c ∈ RetainedUnit.cO S n
  · have hc' : (P.bondEquiv (levelTrans S (n + 1) t)) c ∈ RetainedUnit.cO S n := (P.cO_iso S hn t ht hΩ c).2 hc
    rw [if_pos hc, if_pos hc']
    simp only [bondEquiv, Equiv.coe_fn_mk]
    rw [P.isoForm_deltaB, P.cb_bondImg S hn t ht c, hD c hc]
    congr 1
    obtain ⟨μ, y⟩ := c
    have hcm := P.cm_bondImg S hn t ht (μ, y)
    have h1 : (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 = P.σ μ := by
      unfold bondImg; split_ifs <;> rfl
    have hcb1 : (RetainedUnit.cb (hS S) S.mT S.k n (μ, y)).1 = μ := rfl
    rw [hcm, h1, hcb1]
    by_cases hf : P.neg μ = true
    · simp only [hf, ↓reduceIte]
      exact (P.qinv_config_neg _ _ V μ (hS S) hf (hl (μ, y) hc hf) (D (μ, y))).symm
    · have hf' : P.neg μ = false := by simpa using hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [P.qinv_config _ _ V μ (hS S) hf']
  · have hc' : ¬ (P.bondEquiv (levelTrans S (n + 1) t)) c ∈ RetainedUnit.cO S n :=
      fun h => hc ((P.cO_iso S hn t ht hΩ c).1 h)
    rw [if_neg hc, if_neg hc']

/-- The value of a transported form at the image of a bond. -/
lemma isoForm_at_bondImg {n : ℕ} [NeZero n] (t : Site n) (V : Config N n) (B : Form1 N n) (b : Fin 4 × Site n) :
    RetainedUnit.isoForm P t V B (P.bondImg t b).1 (P.bondImg t b).2 =
      if P.neg b.1 then -Ad (V b.1 b.2)⁻¹ (B b.1 b.2) else B b.1 b.2 := by
  obtain ⟨μ, z⟩ := b
  by_cases hf : P.neg μ = true
  · have hw : P.apply z + t - unit n (P.σ μ) - t + unit n (P.σ μ) = P.apply z := by abel
    simp only [bondImg, hf, ↓reduceIte, RetainedUnit.isoForm, form, Equiv.symm_apply_apply, hw, inv_apply']
  · simp only [bondImg, hf, Bool.false_eq_true, ↓reduceIte, RetainedUnit.isoForm, form, Equiv.symm_apply_apply,
      add_sub_cancel_right, inv_apply']

/-- **`𝖻^*(𝒪)` is preserved**: the bonds of `𝖻(𝒪)` and the central bonds of `𝖼(𝒪)` are. -/
lemma bStarO_iso (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    P.bondImg (levelTrans S n t) b ∈ RetainedUnit.bStarO S n ↔ b ∈ RetainedUnit.bStarO S n := by
  simp only [RetainedUnit.bStarO, Set.mem_diff, P.bO_iso S hn t ht hΩ, Set.mem_image]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨c', hc', e⟩ => ?_, fun ⟨c, hc, e⟩ => ?_⟩
  · refine ⟨(P.bondEquiv (levelTrans S (n + 1) t)).symm c', (P.cO_iso S hn t ht hΩ _).1 ?_, ?_⟩
    · rw [show P.bondImg (levelTrans S (n + 1) t) ((P.bondEquiv (levelTrans S (n + 1) t)).symm c') = c' from
        (P.bondEquiv (levelTrans S (n + 1) t)).apply_symm_apply c']
      exact hc'
    · apply (P.bondEquiv (levelTrans S n t)).injective
      show P.bondImg (levelTrans S n t) _ = P.bondImg (levelTrans S n t) b
      rw [← P.cb_bondImg S hn t ht, show P.bondImg (levelTrans S (n + 1) t) ((P.bondEquiv (levelTrans S (n + 1) t)).symm c')
        = c' from (P.bondEquiv (levelTrans S (n + 1) t)).apply_symm_apply c']
      exact e
  · refine ⟨P.bondImg (levelTrans S (n + 1) t) c, (P.cO_iso S hn t ht hΩ c).2 hc, ?_⟩
    rw [RetainedUnit.centralBond, P.cb_bondImg S hn t ht, ← e]

/-- **The restriction to `𝖻^*(𝒪)` commutes with the transport**. -/
lemma restrictStarV_config (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.restrictStarV S n (RetainedUnit.isoForm P (levelTrans S n t) V B) =
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.restrictStarV S n B) := by
  classical
  funext ν w
  obtain ⟨b, hb⟩ : ∃ b, P.bondImg (levelTrans S n t) b = (ν, w) :=
    ⟨(P.bondEquiv (levelTrans S n t)).symm (ν, w), (P.bondEquiv (levelTrans S n t)).apply_symm_apply (ν, w)⟩
  have hν : ν = (P.bondImg (levelTrans S n t) b).1 := by rw [hb]
  have hw : w = (P.bondImg (levelTrans S n t) b).2 := by rw [hb]
  subst hν hw
  rw [P.isoForm_at_bondImg]
  simp only [RetainedUnit.restrictStarV]
  rw [show ((P.bondImg (levelTrans S n t) b).1, (P.bondImg (levelTrans S n t) b).2) = P.bondImg (levelTrans S n t) b
    from rfl]
  by_cases hs : b ∈ RetainedUnit.bStarO S n
  · have hs' := (P.bStarO_iso S hn t ht hΩ b).2 hs
    rw [if_pos hs', P.isoForm_at_bondImg, if_pos hs]
  · have hs' : ¬ P.bondImg (levelTrans S n t) b ∈ RetainedUnit.bStarO S n := fun h => hs ((P.bStarO_iso S hn t ht hΩ b).1 h)
    rw [if_neg hs', if_neg hs]
    split_ifs <;> simp [Ad]

/-- **`C` read from `V` is transported**: `C_{rV}(B') = (CB)'` for the transport `B'` of `B` at `V`, when the loops of
the reflected bonds of `𝖼(𝒪)` at `rV` are within `¼` of `id` (`restrictStarV_config`, `Qt_config`, `Qt_config_neg`,
`hmapV_config`). -/
theorem CmapV_config (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n))
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) V).hol (lpath (P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c)
        c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S)) (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) -
          1‖ < 1 / 4)
    (B : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.CmapV S n (P.config (levelTrans S n t) V) (RetainedUnit.isoForm P (levelTrans S n t) V B) =
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.CmapV S n V B) := by
  unfold RetainedUnit.CmapV
  rw [P.restrictStarV_config S hn t ht hΩ V B, P.hmapV_config S hn t ht hΩ V
    (fun c => ((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)
      (RetainedUnit.restrictStarV S n B)) _ hl ?_]
  · exact (map_sub (P.isoFormL (levelTrans S n t) V) _ _).symm
  · intro c hc
    obtain ⟨μ, y⟩ := c
    have h1 : (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 = P.σ μ := by
      unfold bondImg; split_ifs <;> rfl
    simp only []
    rw [P.cm_bondImg S hn t ht (μ, y), h1]
    by_cases hf : P.neg μ = true
    · simp only [hf, ↓reduceIte]
      rw [P.Qt_config_neg _ _ V μ (hS S) hf (hl (μ, y) hc hf), Ad_smul, smul_neg]
    · have hf' : P.neg μ = false := by simpa using hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [P.Qt_config _ _ V μ (hS S) hf']

/-- **The bilinear part read from `V` is transported**: `h_{rV}C̃^{(2)}_{rV}(B'₁, B'₂) = (h_VC̃^{(2)}_V(B₁, B₂))'`
(`Ct2bil_config`, `Ct2bil_config_neg`, `hmapV_config`). -/
theorem hmapV_Ct2bil_config (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n))
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) V).hol (lpath (P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c)
        c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S)) (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) -
          1‖ < 1 / 4)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.hmapV S n (P.config (levelTrans S n t) V) (fun c => RetainedUnit.Ct2bil (P.config (levelTrans S n t) V)
        (RetainedUnit.isoForm P (levelTrans S n t) V B) (RetainedUnit.isoForm P (levelTrans S n t) V B')
        (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.hmapV S n V
        (fun c => RetainedUnit.Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))) := by
  refine P.hmapV_config S hn t ht hΩ V _ _ hl fun c hc => ?_
  obtain ⟨μ, y⟩ := c
  have h1 : (P.bondImg (levelTrans S (n + 1) t) (μ, y)).1 = P.σ μ := by
    unfold bondImg; split_ifs <;> rfl
  simp only []
  rw [P.cm_bondImg S hn t ht (μ, y), h1]
  by_cases hf : P.neg μ = true
  · simp only [hf, ↓reduceIte]
    exact P.Ct2bil_config_neg _ _ V μ (hS S) hf (hl (μ, y) hc hf) B B'
  · have hf' : P.neg μ = false := by simpa using hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact P.Ct2bil_config _ _ V μ (hS S) hf' B B'

end Levels

end SignedPerm
end RetainedSmallField
end CoreLean

end
