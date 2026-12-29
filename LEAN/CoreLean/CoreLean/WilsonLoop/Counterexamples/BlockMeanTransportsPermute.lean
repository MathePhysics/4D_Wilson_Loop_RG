module

public import CoreLean.ChartLog
public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Core.AverageLatticeSymm
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The cone condition of the transports is not invariant under the permutations of the axes

The condition `Config.HasBlockMeanTransports` (upstream's `RelativeAverage.GoodAt` at the centres
of the blocks) asks that the relative exponents `Y_i = (1/i) log (V(Γ_i) V(Γ_0)⁻¹)` of the paths of
`𝐆(y, x)` (Core `def:block-paths`, `def:group-mean`(i)) lie in the open ball of radius
`ϱ_m = 2^{-10}`, relative to the *first* path `Γ_0 = RelativeAverage.firstG h x` of an enumeration
of `𝐆(y, x)` chosen by `Fintype.equivFin`.  The choice is not covariant under the permutations of
the axes: at the corner `x = y + (1, 1, 1, 1)` of a block of side `3`, which every permutation
fixes, the first path is fixed, while a permutation `σ` moves the paths, so that at the permuted
configuration the exponents are taken relative to the image of another path.  Relative to another
base the exponents lie only within `2ϱ_m + O(ϱ_m²)` of `0` (exactly `2ϱ_m` when the quotients
commute), the room which `def:group-mean`(i) leaves for the definition of the mean.

This file shows that the condition is indeed not invariant: on the unit lattice of every block
lattice with blocks of side `3`, for every gauge group `G` whose Lie algebra `𝔤` is not `0`, there
is a gauge field `V` with values in `G` (the values `e^{iφX}`, `X ∈ 𝔤` of norm `1`,
`|φ| ≤ 3/4096`, on four bonds, and `1` elsewhere) at which the transports of all the blocks are
means, and a permutation `σ` of the axes such that those of the pull-back `σ^* V` are not
(`exists_hasBlockMeanTransports_not_permute`).  It holds whatever the enumeration: the
configuration is built from the last direction of the first path at the corner.

## Main statements

* `CoreLean.WilsonLoop.exists_hasBlockMeanTransports_not_permute`: the counterexample.
* `CoreLean.WilsonLoop.logM_expU_smul_mul_inv`: the relative exponent of two elements `e^{iθX}`,
  `e^{iθ'X}` of a one-parameter group is `(θ - θ') X`.
* `CoreLean.WilsonLoop.hol_act_permute_stair`: the holonomy of a staircase path in the pull-back
  along a permutation of the axes.

## Consequence

The meanness of the transports read by the form of a step at `ĥU`, `ĥ` the lift of a symmetry of
`T^{(n+1)}`, does not follow from that at `U`, and `gaussianNormalisation_latticeSymm` takes it as
a hypothesis.  The argument, not formalised: for the step `n = 0` of the torus the transports of
the pair are read at no bond (the old sequence has the layer `0` only, where the cone conditions
are empty), the average `V^{(0)}` is the configuration itself, and
`UnitFormData.HasMeanTransports` is `Config.HasBlockMeanTransports` of the configuration at all
the sites of `T^{(1)}`; the lift of a permutation of `T^{(1)}` is the same permutation of `T^{(0)}`
(`CubeGrid.liftSymm_signedPerm`).  So the configuration of this file, read on a torus with
`L = 3`, is a gauge field with values in `G` at which the transports are means at `U` and not at
`ĥU`, for every `G` with `𝔤 ≠ 0`.

## References

* Core `def:block-paths`, `def:group-mean`, `lem:group-mean`, `def:grid-maps`(iii) and the remark
  after it, `lem:permuted-grid-maps`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RelativeAverage BlockPaths LatticePaths

/-! ### One-parameter groups -/

section Phase

variable {X : Matrix (Fin N) (Fin N) ℂ}

/-- `e^{iθX} e^{-iθ'X} = e^{i(θ - θ')X}`. -/
private theorem val_expU_mul_inv (θ θ' : ℝ) :
    ((expU ((Complex.I * θ) • X) * (expU ((Complex.I * θ') • X))⁻¹ : GLN) : Mat) =
      exp ((Complex.I * ((θ - θ' : ℝ) : ℂ)) • X) := by
  have hc : Commute ((Complex.I * θ) • X) (-((Complex.I * θ') • X)) :=
    (((Commute.refl X).smul_left _).smul_right _).neg_right
  rw [expU_inv, Units.val_mul, expU_val, expU_val, ← Matrix.exp_add_of_commute _ _ hc, ← neg_smul,
    ← add_smul]
  congr 2
  push_cast
  ring

/-- **The relative exponent of two elements of a one-parameter group**:
`(1/i) log (e^{iθX} e^{-iθ'X}) = (θ - θ') X` for `|θ - θ'| ‖X‖ < log 2`, and the quotient lies in
the domain of the logarithm series. -/
theorem logM_expU_smul_mul_inv {θ θ' : ℝ} (h : |θ - θ'| * ‖X‖ < Real.log 2) :
    (1 / Complex.I : ℂ) •
        LogM ((expU ((Complex.I * θ) • X) * (expU ((Complex.I * θ') • X))⁻¹ : GLN) : Mat) =
      ((θ - θ' : ℝ) : ℂ) • X ∧
    ‖((expU ((Complex.I * θ) • X) * (expU ((Complex.I * θ') • X))⁻¹ : GLN) : Mat) - 1‖ < 1 := by
  have hn : ‖(Complex.I * ((θ - θ' : ℝ) : ℂ)) • X‖ < Real.log 2 := by
    rwa [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [val_expU_mul_inv, LogM_exp hn, smul_smul, one_div, inv_mul_cancel_left₀ Complex.I_ne_zero]
  exact ⟨rfl, norm_exp_sub_one_lt_one hn⟩

end Phase

/-! ### The configuration -/

section Config

variable {n : ℕ} [NeZero n]

/-- The corner `(1, 1, 1, 1)` of the block of radius `1`, as a point of `Pts 1`. -/
def blockCorner : Pts 1 := fun _ ↦ 2

/-- The offset of the corner from the centre of its block is `(1, 1, 1, 1)`. -/
@[simp]
private theorem offP_blockCorner : offP 1 blockCorner = 1 := by
  funext σ
  simp [offP, blockCorner]

/-- The configuration with the values `u μ` on the four bonds `(1 - e_μ, 1)` which end at the
site `1 = (1, 1, 1, 1)`, and `1` elsewhere. -/
def cornerConfig (u : Fin 4 → GLN) : Config N n :=
  fun μ z ↦ if z + unit n μ = 1 then u μ else 1

omit [NeZero n] in
/-- The value of `cornerConfig u` at a bond neither end of which is `1` is `1`. -/
private theorem val_cornerConfig_of_ne (u : Fin 4 → GLN) {b : Bond n} (hs : b.site ≠ 1)
    (hp : b.plus ≠ 1) : (cornerConfig u).val b = 1 := by
  obtain ⟨z, μ, s⟩ := b
  cases s
  · simp [Config.val, cornerConfig, hs]
  · simp only [Bond.plus, ↓reduceIte] at hp
    simp [Config.val, cornerConfig, hp]

/-- The holonomy of `cornerConfig u` along a path which avoids the site `1` is `1`. -/
private theorem hol_cornerConfig_of_ne (u : Fin 4 → GLN) {γ : List (Bond n)}
    (hγ : ∀ t ∈ γ, t.site ≠ 1 ∧ t.plus ≠ 1) : (cornerConfig u).hol γ = 1 := by
  induction γ with
  | nil => rfl
  | cons b γ ih =>
    rw [hol_cons, val_cornerConfig_of_ne u (hγ b (by simp)).1 (hγ b (by simp)).2,
      ih fun t ht ↦ hγ t (List.mem_cons_of_mem _ ht), one_mul]

omit [NeZero n] in
/-- The point of the offset `1 = (1, 1, 1, 1)` from `0` is the site `1`. -/
theorem ofs_zero_one : ofs (0 : Site n) 1 = 1 := by
  funext σ
  simp [ofs]

omit [NeZero n] in
/-- A point whose offset from `0` vanishes in some direction is not the site `1`. -/
theorem ofs_zero_ne_one [Nontrivial (ZMod n)] {v : Fin 4 → ℤ} {σ : Fin 4} (hv : v σ = 0) :
    ofs (0 : Site n) v ≠ 1 := fun h ↦ by
  simpa [ofs, hv] using congrFun h σ

/-- **The staircase path from `0` to `1` along an ordering `P ++ [d]` of the four axes** has the
holonomy `u d` in `cornerConfig u`: only its last bond ends at `1`. -/
private theorem hol_cornerConfig_stair [Nontrivial (ZMod n)] (u : Fin 4 → GLN) (P : List (Fin 4))
    (d : Fin 4) (hP : (P ++ [d]).Perm [0, 1, 2, 3]) :
    (cornerConfig (n := n) u).hol (stair 0 1 (P ++ [d]) 0) = u d := by
  have hnd : (P ++ [d]).Nodup := hP.nodup_iff.2 (by decide)
  have hdP : d ∉ P := by
    rw [List.nodup_append] at hnd
    exact fun h ↦ hnd.2.2 d h d (List.mem_singleton_self d) rfl
  have hoffs : offs 1 P + Pi.single d 1 = 1 := by
    have h := offs_perm 1 hP
    rwa [offs_append, show offs (1 : Fin 4 → ℤ) [d] = Pi.single d 1 by simp [offs]] at h
  -- the bonds before the last keep the coordinate `d` at `0`
  have h1 : (cornerConfig (n := n) u).hol (stair 0 1 P 0) = 1 := by
    refine hol_cornerConfig_of_ne u fun t ht ↦ ?_
    obtain ⟨v, v', hv, hv', hs, hp⟩ := mem_stair 0 1 P 0
      (hnd.sublist (List.sublist_append_left _ _)) t ht
    rw [hs, hp]
    exact ⟨ofs_zero_ne_one ((hv d).1 hdP), ofs_zero_ne_one ((hv' d).1 hdP)⟩
  have hlast : ofs (0 : Site n) (offs 1 P) + unit n d = 1 := by
    have h := ofs_add_single (0 : Site n) (offs 1 P) d 1
    rw [hoffs, ofs_zero_one, one_smul] at h
    exact h.symm
  rw [stair_append, hol_append, zero_add, h1, one_mul]
  simp [stair, segZ, seg, hol_cons, Config.val, cornerConfig, hlast]

/-- **The pull-back along a permutation `σ` of the axes of a staircase path from `0`**: its
holonomy in `σ^* V` is that of the staircase path along the permuted ordering in `V`. -/
theorem hol_act_permute_stair (σ : Equiv.Perm (Fin 4)) (V : Config N n) (l : List (Fin 4)) :
    (AverageHolo.act (LatticeSymm.permute σ : LatticeSymm n).bond V).hol (stair 0 1 l 0) =
      V.hol (stair 0 1 (l.map σ) 0) := by
  rw [AverageHolo.act_hol (LatticeSymm.permute σ).bond_rev, LatticeSymm.bond_permute,
    AverageHolo.map_permB_stair]
  congr 2

end Config

/-! ### The blocks of side `3` -/

section Blocks

variable {m : ℕ} [NeZero m]

/-- **The site `1` lies in the block of `0` only, at the offset `(1, 1, 1, 1)`**: on the unit
lattice of a block lattice with blocks of side `3`, if the point of the offset `v`,
`|v_σ| ≤ 1`, from the centre `3 z` of a block is `1`, then `z = 0` and `v = 1`. -/
private theorem eq_zero_and_eq_one_of_ofs_scaleSite_eq_one {z : Site m} {v : Fin 4 → ℤ}
    (hv : ∀ σ, -1 ≤ v σ ∧ v σ ≤ 1) (h : ofs (scaleSite 3 z) v = 1) : z = 0 ∧ v = 1 := by
  have key : ∀ σ, z σ = 0 ∧ v σ = 1 := fun σ ↦ by
    have e := congrFun h σ
    simp only [ofs, scaleSite, Pi.add_apply, Pi.one_apply] at e
    have e' : (((3 * (z σ).val : ℕ) : ℤ) + v σ : ZMod (3 * m)) = ((1 : ℤ) : ZMod (3 * m)) := by
      push_cast at e ⊢
      exact e
    rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub] at e'
    obtain ⟨k, hk⟩ := e'
    have hz := ZMod.val_lt (z σ)
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    obtain ⟨h1, h2⟩ := hv σ
    push_cast at hk
    have hk2 : 1 - (3 * ((z σ).val : ℤ) + v σ) = 3 * ((m : ℤ) * k) := by linear_combination hk
    generalize hw : (m : ℤ) * k = w at hk2
    have hv1 : v σ = 1 := by omega
    have hzk : ((z σ).val : ℤ) = -w := by omega
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk' | hk' | hk'
      · nlinarith
      · exact hk'
      · nlinarith
    refine ⟨?_, hv1⟩
    rw [← ZMod.val_eq_zero]
    subst hk0
    omega
  exact ⟨funext fun σ ↦ (key σ).1, funext fun σ ↦ (key σ).2⟩

/-- The offsets of the points of a path of `𝐆(y, x)`, `x` in the block of radius `1`, are at most
`1` in absolute value, and equal to `1` in a direction only where the offset of `x` is. -/
private theorem partial_ordG_bounds {x : Pts 1} {Γ : Ords (offP 1 x)} {v : Fin 4 → ℤ}
    (hv : Partial 0 (offP 1 x) (ordG 1 x Γ) v) (σ : Fin 4) :
    (-1 ≤ v σ ∧ v σ ≤ 1) ∧ (v σ = 1 → offP 1 x σ = 1) := by
  have hσ : σ ∈ ordG 1 x Γ := (ordG_perm 1 x Γ).mem_iff.2 (by fin_cases σ <;> decide)
  have hb := (hv σ).2 hσ
  have hx := offP_inM 1 x σ
  simp only [Pi.zero_apply, sub_zero, LatticePaths.Btw] at hb
  push_cast at hx
  omega

/-- **The paths of the blocks other than the corner of the block of `0` avoid the site `1`**, so
that their holonomies in `cornerConfig u` are `1`. -/
private theorem holG_cornerConfig_of_ne (u : Fin 4 → GLN) {z : Site m} {x : Pts 1}
    (h : ¬(z = 0 ∧ x = blockCorner)) (Γ : Ords (offP 1 x)) :
    holG (cornerConfig (n := 3 * m) u) (scaleSite 3 z) 1 x Γ = 1 := by
  refine hol_cornerConfig_of_ne u fun t ht ↦ ?_
  have hnd : (ordG 1 x Γ).Nodup := (ordG_perm 1 x Γ).nodup_iff.2 (by decide)
  obtain ⟨v, v', hv, hv', hs, hp⟩ := mem_stair _ _ _ 0 hnd t ht
  have key : ∀ w : Fin 4 → ℤ, Partial 0 (offP 1 x) (ordG 1 x Γ) w →
      ofs (scaleSite 3 z) w ≠ 1 := fun w hw hw1 ↦ by
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_one_of_ofs_scaleSite_eq_one
      (fun σ ↦ (partial_ordG_bounds hw σ).1) hw1
    refine h ⟨rfl, offP_inj 1 ?_⟩
    rw [offP_blockCorner]
    funext σ
    exact (partial_ordG_bounds hw σ).2 rfl
  rw [hs, hp]
  exact ⟨key v hv, key v' hv'⟩

/-- The orderings of the paths to the corner are orderings of the four axes. -/
private theorem perm_ords_blockCorner (Γ : Ords (offP 1 blockCorner)) : Γ.1.Perm [0, 1, 2, 3] :=
  (ords_perm Γ).trans (by simp only [offP_blockCorner]; decide)

/-- The last axis of an ordering of the paths to the corner: the direction of the last bond. -/
def lastAxis (Γ : Ords (offP 1 blockCorner)) : Fin 4 :=
  Γ.1.getLast fun h ↦ by simpa [h] using (perm_ords_blockCorner Γ).length_eq

/-- An ordering of the paths to the corner is its ordering without the last axis, followed by the
last axis. -/
private theorem dropLast_append_lastAxis (Γ : Ords (offP 1 blockCorner)) :
    Γ.1.dropLast ++ [lastAxis Γ] = Γ.1 :=
  List.dropLast_append_getLast _

/-- The staircase paths to the corner are those of the offset `(1, 1, 1, 1)`. -/
private theorem stair_offP_blockCorner {n : ℕ} [NeZero n] (y : Site n) (l : List (Fin 4)) :
    stair y (offP 1 blockCorner) l 0 = stair y 1 l 0 := by
  rw [offP_blockCorner]

/-- **The holonomy of a path to the corner of the block of `0`** in `cornerConfig u` is the value
`u` at its last axis. -/
private theorem holG_cornerConfig_blockCorner (u : Fin 4 → GLN) (Γ : Ords (offP 1 blockCorner)) :
    holG (cornerConfig (n := 3 * m) u) (scaleSite 3 0) 1 blockCorner Γ = u (lastAxis Γ) := by
  have : Fact (1 < 3 * m) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩
  have h0 : scaleSite 3 (0 : Site m) = 0 := funext fun _ ↦ by simp [scaleSite]
  rw [holG, stair_ordG, h0, stair_offP_blockCorner, ← dropLast_append_lastAxis,
    hol_cornerConfig_stair]
  rw [dropLast_append_lastAxis]
  exact perm_ords_blockCorner Γ

/-- **The holonomy of a path to the corner in the pull-back `σ^* cornerConfig u`** along a
permutation `σ` of the axes is the value `u` at the image of its last axis. -/
private theorem holG_act_permute_cornerConfig_blockCorner (u : Fin 4 → GLN) (σ : Equiv.Perm (Fin 4))
    (Γ : Ords (offP 1 blockCorner)) :
    holG (AverageHolo.act (LatticeSymm.permute σ).bond (cornerConfig (n := 3 * m) u))
      (scaleSite 3 0) 1 blockCorner Γ = u (σ (lastAxis Γ)) := by
  have : Fact (1 < 3 * m) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩
  have h0 : scaleSite 3 (0 : Site m) = 0 := funext fun _ ↦ by simp [scaleSite]
  rw [holG, stair_ordG, h0, stair_offP_blockCorner, hol_act_permute_stair,
    ← dropLast_append_lastAxis, List.map_append, List.map_singleton, hol_cornerConfig_stair]
  rw [← List.map_singleton, ← List.map_append, dropLast_append_lastAxis]
  have e : ([0, 1, 2, 3] : List (Fin 4)) = List.finRange 4 := by decide
  exact ((perm_ords_blockCorner Γ).map σ).trans (e ▸ σ.map_finRange_perm)

/-- Every axis is the last axis of an ordering of the paths to the corner. -/
private theorem exists_lastAxis_eq (d : Fin 4) :
    ∃ Γ : Ords (offP 1 blockCorner), lastAxis Γ = d := by
  have hd : d ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases d <;> decide
  have hP : (([0, 1, 2, 3] : List (Fin 4)).erase d ++ [d]).Perm [0, 1, 2, 3] :=
    (List.perm_append_singleton _ _).trans (List.perm_cons_erase hd).symm
  refine ⟨⟨_, List.mem_toFinset.2 (List.mem_permutations.2 (hP.trans ?_))⟩, ?_⟩
  · simp only [offP_blockCorner]
    decide
  · simp [lastAxis]

end Blocks

/-! ### The relative exponents -/

section Exponents

variable {n : ℕ} {V : Config N n} {y : Site n}

/-- Where all the paths of `𝐆(y, x)` have the holonomy `1`, the quotients are `1`. -/
theorem quotG_eq_one_of_holG {h : ℕ} {x : Pts h} (hV : ∀ Γ, holG V y h x Γ = 1)
    (i : Fin (nG h x)) : quotG V y h x i = 1 := by
  simp [quotG, hV]

/-- Where all the paths of `𝐆(y, x)` have the holonomy `1`, the relative exponents vanish. -/
theorem expsG_eq_zero_of_holG {h : ℕ} {x : Pts h} (hV : ∀ Γ, holG V y h x Γ = 1) :
    expsG V y h x = 0 := by
  funext i
  simp [expsG, hV, LogM_one]

/-- **The relative exponents at the corner of a configuration with values of a one-parameter
group along the paths to the corner**: if the path `Γ` has the holonomy `e^{iψ(a)X}`, `a` its last
axis, the relative exponent of `Γ` is `(ψ(a) - ψ(a₀)) X`, `a₀` the last axis of the first path, and
the quotient lies in the domain of the logarithm series. -/
private theorem expsG_blockCorner_of_holG {X : Mat} {ψ : Fin 4 → ℝ}
    (hψ : ∀ a b, |ψ a - ψ b| * ‖X‖ < Real.log 2)
    (hV : ∀ Γ, holG V y 1 blockCorner Γ = expU ((Complex.I * ψ (lastAxis Γ)) • X))
    (i : Fin (nG 1 blockCorner)) :
    expsG V y 1 blockCorner i = ((ψ (lastAxis (enumG 1 blockCorner i)) -
      ψ (lastAxis (firstG 1 blockCorner)) : ℝ) : ℂ) • X ∧
    ‖((quotG V y 1 blockCorner i : GLN) : Mat) - 1‖ < 1 := by
  rw [expsG, quotG, hV, hV]
  exact logM_expU_smul_mul_inv (hψ _ _)

end Exponents

/-! ### The counterexample -/

/-- The counterexample for a direction `X ∈ 𝔤` of norm `1`. -/
private theorem exists_hasBlockMeanTransports_not_permute_of_norm_eq_one {G : GaugeGroup N}
    {X : Mat} (hX : X ∈ G.lie) (hX1 : ‖X‖ = 1) (m : ℕ) [NeZero m] :
    ∃ (V : Config N (3 * m)) (σ : Equiv.Perm (Fin 4)), LatticeKappa.IsGField G V ∧
      V.HasBlockMeanTransports 3 Finset.univ ∧
      ¬(AverageHolo.act (LatticeSymm.permute σ).bond V).HasBlockMeanTransports 3 Finset.univ := by
  set μ₀ := lastAxis (firstG 1 blockCorner)
  have hax : ∀ μ : Fin 4, μ ≠ μ + 1 ∧ μ ≠ μ + 2 ∧ μ + 1 ≠ μ + 2 := by decide
  obtain ⟨h01, h02, h12⟩ := hax μ₀
  set a : ℝ := 3 / 4096
  set φ : Fin 4 → ℝ := fun μ ↦ if μ = μ₀ + 1 then a else if μ = μ₀ + 2 then -a else 0
  have hφ : ∀ μ, |φ μ| ≤ a := fun μ ↦ by
    simp only [φ, a]
    split_ifs <;> norm_num
  have hφ0 : φ μ₀ = 0 := by simp [φ, h01, h02]
  have hlog : (1 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hψ : ∀ τ : Equiv.Perm (Fin 4), ∀ b c, |φ (τ b) - φ (τ c)| * ‖X‖ < Real.log 2 :=
    fun τ b c ↦ by
      have := abs_sub (φ (τ b)) (φ (τ c))
      have := hφ (τ b)
      have := hφ (τ c)
      rw [hX1, mul_one]
      simp only [a] at *
      linarith
  have hnorm : ∀ c : ℝ, ‖(c : ℂ) • X‖ = |c| := fun c ↦ by
    rw [norm_smul, hX1, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set u : Fin 4 → GLN := fun μ ↦ expU ((Complex.I * φ μ) • X)
  set V : Config N (3 * m) := cornerConfig u
  set σ := Equiv.swap μ₀ (μ₀ + 1)
  refine ⟨V, σ, fun μ z ↦ ?_, fun y _ ↦ ?_, fun hW ↦ ?_⟩
  · simp only [V, cornerConfig]
    split_ifs
    · exact hX.2 _
    · exact one_mem _
  · change GoodAt V (scaleSite 3 y) 1
    have hcorner : ∀ i, y = 0 → expsG V (scaleSite 3 y) 1 blockCorner i =
        ((φ (lastAxis (enumG 1 blockCorner i)) - φ μ₀ : ℝ) : ℂ) • X ∧
        ‖((quotG V (scaleSite 3 y) 1 blockCorner i : GLN) : Mat) - 1‖ < 1 := by
      rintro i rfl
      exact expsG_blockCorner_of_holG (n := 3 * m) (ψ := φ) (hψ 1)
        (holG_cornerConfig_blockCorner (m := m) u) i
    have hone : ∀ x, ¬(y = 0 ∧ x = blockCorner) → ∀ Γ, holG V (scaleSite 3 y) 1 x Γ = 1 :=
      fun x hx ↦ holG_cornerConfig_of_ne _ hx
    refine ⟨fun x i ↦ ?_, fun x ↦ (pi_norm_lt_iff (by norm_num)).2 fun i ↦ ?_⟩
    · by_cases hx : y = 0 ∧ x = blockCorner
      · obtain ⟨hy, rfl⟩ := hx
        exact (hcorner i hy).2
      · simp [quotG_eq_one_of_holG (hone x hx)]
    · by_cases hx : y = 0 ∧ x = blockCorner
      · obtain ⟨hy, rfl⟩ := hx
        rw [(hcorner i hy).1, hnorm, hφ0, sub_zero]
        exact (hφ _).trans_lt (by norm_num [a])
      · simp [expsG_eq_zero_of_holG (hone x hx)]
  · have h := (hW 0 (Finset.mem_univ _)).2 blockCorner
    obtain ⟨Γ, hΓ⟩ := exists_lastAxis_eq (μ₀ + 2)
    have he := (expsG_blockCorner_of_holG (n := 3 * m)
      (V := AverageHolo.act (LatticeSymm.permute σ).bond V) (y := scaleSite 3 0)
      (ψ := fun b ↦ φ (σ b)) (hψ σ)
      (holG_act_permute_cornerConfig_blockCorner (m := m) u σ)
      ((enumG 1 blockCorner).symm Γ)).1
    rw [Equiv.apply_symm_apply, hΓ] at he
    have h' : ‖expsG (AverageHolo.act (LatticeSymm.permute σ).bond V) (scaleSite 3 0) 1
        blockCorner‖ < 1 / 1024 := h
    have hle := (norm_le_pi_norm _ ((enumG 1 blockCorner).symm Γ)).trans_lt h'
    rw [he, hnorm] at hle
    have hσ2 : σ (μ₀ + 2) = μ₀ + 2 := Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm
    have hσ0 : σ μ₀ = μ₀ + 1 := Equiv.swap_apply_left _ _
    rw [hσ2, hσ0] at hle
    simp only [φ, h12.symm, ite_true, ite_false, a] at hle
    norm_num at hle

/-- **`Config.HasBlockMeanTransports` is not invariant under the permutations of the axes.**  On
the unit lattice of every block lattice with blocks of side `3`, for every gauge group `G` whose
Lie algebra `𝔤` is not `0`, there are a gauge field `V` with values in `G` at which the transports
of all the blocks are holomorphic means and a permutation `σ` of the axes such that those of the
pull-back `σ^* V`, `(σ^* V)(b) = V(σ b)`, are not.

The field has the values `e^{iφ_μ X}`, `X ∈ 𝔤` of norm `1`, on the four bonds `(1 - e_μ, 1)` and
`1` elsewhere, with `φ_{μ₀} = 0`, `φ_{μ₀+1} = a`, `φ_{μ₀+2} = -a`, `a = 3/4096`, where `μ₀` is the
last axis of the first path to the corner `1` of the block of `0` (`RelativeAverage.firstG`), and
`σ = (μ₀ μ₀+1)`.  The relative exponents at the corner are `(φ_{last Γ} - φ_{μ₀}) X`, of norm at
most `a < 2^{-10}`, at `V`, and `(φ_{σ(last Γ)} - φ_{μ₀+1}) X`, which is `-2a X` for the paths
ending in the direction `μ₀ + 2`, at `σ^* V`. -/
theorem exists_hasBlockMeanTransports_not_permute {G : GaugeGroup N}
    (h𝔤 : ∃ X ∈ G.lie, X ≠ 0) (m : ℕ) [NeZero m] :
    ∃ (V : Config N (3 * m)) (σ : Equiv.Perm (Fin 4)), LatticeKappa.IsGField G V ∧
      V.HasBlockMeanTransports 3 Finset.univ ∧
      ¬(AverageHolo.act (LatticeSymm.permute σ).bond V).HasBlockMeanTransports 3 Finset.univ := by
  obtain ⟨X, hX, hX0⟩ := h𝔤
  refine exists_hasBlockMeanTransports_not_permute_of_norm_eq_one
    (G.smul_mem_lie hX ‖X‖⁻¹) ?_ m
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hX0)]

end WilsonLoop

end CoreLean
