module

public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedNestedDirichlet
public import CoreLean.WilsonLoop.Core.CutSource
public import CoreLean.WilsonLoop.Core.FaceLift
public import CoreLean.WilsonLoop.Core.MovedLevelsOnBlocks
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOnto
public import CoreLean.WilsonLoop.Core.SitesWithBlocksIn

/-!
# The lift of a datum on a bond of the layers

Core `def:chain-fields` lifts a datum `Z` on a bond `c` of a layer successively down to the fine
lattice, at the successive averages `U^{(l)}` of a configuration `U`, with the lift
`𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹` of each subdivision (`Core/FaceLift.lean`).  The composition `I_c` satisfies
`Q I_c Z = 1_c Z`, and so `I_c^*Q^*ν = ν(c)`: with it the source at the cut
(`eq:cut-source`) recovers `ν` from the current `Q^*ν` on the bonds in and between the blocks of
`c`.

## Main definitions

* `CoreLean.MultiscaleAverages.stepLift`: the lift `𝓛` of the `1`-forms by one level, face by face;
  `CoreLean.MultiscaleAverages.compLift`: the composition of these lifts from `T^{(j)}` to
  `T^{(0)}`.
* `CoreLean.SequenceOperators.bondLift`: the lift `I_c`;
  `CoreLean.SequenceOperators.bondLiftSum`: the lifts of all bonds of the layers together.
* `CoreLean.SequenceOperators.HasBondLift hG L a`: `Q I_c Z = 1_c Z` at the configurations
  `e^{iX}U` with the bounds `eq:base-setting` for `U` and a constant `α ≤ a`, and `L^{j(c)}‖X‖ ≤ a`,
  for the bonds `c` which no bond of a coarser layer has in or between its blocks.

## Main statements

* `CoreLean.MultiscaleAverages.Qstep_stepLift`, `CoreLean.MultiscaleAverages.Qcomp_compLift`: the
  averages invert the lifts.
* `CoreLean.MultiscaleAverages.exists_Qlin_faceLift_Mpow_eq`: `Q𝓛 = 1` at the averages of a regular
  configuration.
* `CoreLean.SequenceOperators.bondLift_apply_ne_zero`: `I_c Z` lives on the fine bonds which join
  the two blocks of `c`.
* `CoreLean.SequenceOperators.Qseq_bondLift_of_le`, `CoreLean.SequenceOperators.exists_hasBondLift`:
  **`Q I_c Z = 1_c Z`**.
* `CoreLean.SequenceOperators.transpose_bondLiftSum_apply_eq`: **`I_c^*Q^*ν = ν(c)`**.
* `CoreLean.SequenceOperators.Qseq_one_bondLift_ne_zero`: the condition on the coarser bonds is
  needed.

## Implementation notes

* **Complex configurations.**  The Core forms `I_c` at the complex configurations of
  `eq:base-setting-complex`.  So `U` is replaced by `e^{iX}U` with a form `X` of matrices, small on
  the blocks of `c` only.  The averages of such a field on the blocks of the levels below `c` are
  described in `Core/MovedLevelsOnBlocks.lean`.
* **The coarser bonds.**  The Core states `Q I_c Z = 1_c Z` for every bond `c`.  This is too strong.
  A bond `c'` of the layer `j + 1` may have an end outside `Ω_{j+1}`, and the block of that end
  contains bonds `c` of the layer `j`.  The average at `c'` reads the averages at these bonds, so it
  does not vanish on `I_c Z`: this is so at `U = 1` when `c` and `c'` have the same direction
  (`Qseq_one_bondLift_ne_zero`).  The identity holds for the bonds `c` which do not lie in or
  between the blocks of a bond of a coarser layer, and `HasBondLift` assumes this.  The Core uses
  the lift only for the bonds `c` of the layer `h` at distance at most `17/2 M_c a_h` from `𝒲₂`,
  where the condition is to be checked.
* **The finer bonds.**  The averages of the lift on `T^{(i)}`, `i < j(c)`, live on bonds with an end
  in `Ω_{i+1}`, as `c` has an end in `Ω_{j(c)}`, and no bond of the layer `i` has one
  (`IsFaceBond`, `Qseq_apply_of_Qcomp_eq_bondSingle`).
* **The trivial configuration.**  At `U = 1` the lift of a face is the face spread, and the
  composition is `MultiscaleAverages.spreadComp` (`Core/FaceSpread.lean`), with which
  `Core/SequenceBondAverageOnto.lean` proves that `Q(1)` is onto.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:cut-source`, `lem:cut-source-size`,
  `def:operators`(i), `eq:composite-linear-part`, `prop:regular-averages`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RelativeAverage RegularAverages BlockHolonomies LatticeKappa StraightExtension BoxGeometry
  AxialStraightLattice AverageHolo
open scoped Matrix.Norms.L2Operator

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The blocks of a lattice tile it -/

/-- The block about the second end of a bond, `B(c_+) = B(L(y + e_μ))`. -/
theorem bp_up_iff (hj : j < k) {y : Site (nn h m k (j + 1))} {μ : Fin 4} {z : Site (nn h m k j)} :
    Bp (up h m k j y) h μ z ↔ Bm (up h m k j (y + unit _ μ)) h z := by
  have hn := four_mul_add_two_le_nn h m k j hj
  rw [← SFCov.ofs_up_single h m k j hj]
  refine ⟨fun hz ↦ ?_, fun hz ↦ bp_of_bm_plus hn hz⟩
  have e : ofs (ofs (up h m k j y) (Pi.single μ ((2 * h + 1 : ℕ) : ℤ)))
      (rep (up h m k j y) h z - Pi.single μ ((2 * h + 1 : ℕ) : ℤ)) = z := by
    rw [ofs_ofs, add_sub_cancel, ofs_rep]
  rw [← e]
  refine bm_ofs hn fun σ ↦ ?_
  have := hz σ
  by_cases hσ : σ = μ
  · subst hσ
    have := this.2 rfl
    simp only [Pi.sub_apply, Pi.single_eq_same]
    push_cast
    omega
  · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero] using this.1 hσ

/-- A site lies in one block only. -/
theorem eq_of_bm_up (hj : j < k) {y y' : Site (nn h m k (j + 1))} {z : Site (nn h m k j)}
    (hz : Bm (up h m k j y) h z) (hz' : Bm (up h m k j y') h z) : y = y' :=
  ((ofs_up_eq_ofs_up_iff hj (a := rep (up h m k j y) h z) (b := rep (up h m k j y') h z) fun σ ↦ by
    have h1 := hz σ
    have h2 := hz' σ
    rw [abs_lt]
    push_cast
    constructor <;> omega).1 ((ofs_rep _ h z).trans (ofs_rep _ h z).symm)).1

/-- **The faces between the blocks are disjoint** (Core, `def:chain-fields`, "the inverse acts
separately on each face"): the average at a bond `(y, y + e_κ)` of `T^{(j+1)}` does not read a form
on the face of another bond. -/
theorem Qlin_up_eq_zero_of_carriedByFace (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)
    (V : Config N (nn h m k j)) {κ κ' : Fin 4} {y y' : Site (nn h m k (j + 1))}
    {B : Form1 N (nn h m k j)} (hB : CarriedByFace (up h m k j y') κ' h B)
    (hne : (κ', y') ≠ (κ, y)) : Qlin V (up h m k j y) κ h B = 0 := by
  have hn3 : 2 < nn h m k (j + 1) := by
    have := nn_succ h m k j hj
    by_contra hle
    have : (2 * h + 1) * nn h m k (j + 1) ≤ (2 * h + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 : (1 : ZMod (nn h m k (j + 1))) ≠ 0 := fun e ↦ by
    have := (ZMod.natCast_eq_zero_iff 1 _).1 (by exact_mod_cast e)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  have h2 : (1 + 1 : ZMod (nn h m k (j + 1))) ≠ 0 := fun e ↦ by
    have := (ZMod.natCast_eq_zero_iff 2 _).1 (by push_cast; rw [← e]; norm_num)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  rw [Qlin_box' (B' := 0) V (by omega) fun ν z hz ↦ ?_, map_zero]
  by_contra h0
  obtain ⟨rfl, hm, hp⟩ := hB ν z h0
  rw [bp_up_iff hj] at hp
  simp only [BoxBond, bp_up_iff hj] at hz
  have hz1 := hz.1.imp (eq_of_bm_up hj hm) (eq_of_bm_up hj hm)
  have hz2 := hz.2.imp (eq_of_bm_up hj hp) (eq_of_bm_up hj hp)
  have hu (α β : Fin 4) : unit (nn h m k (j + 1)) α β = if β = α then 1 else 0 := by
    simp only [unit, Pi.single_apply]
  rcases hz1 with rfl | rfl
  · rcases hz2 with e | e
    · have := congrFun (add_eq_left.1 e) ν
      rw [hu, ite_eq_left rfl] at this
      exact h1 this
    · have := congrFun (add_left_cancel e) ν
      rw [hu, hu, ite_eq_left rfl] at this
      split_ifs at this with hν
      · exact hne (by rw [hν])
      · exact h1 this
  · rcases hz2 with e | e
    · rw [add_assoc] at e
      have := congrFun (add_eq_left.1 e) ν
      rw [Pi.add_apply, hu, hu, ite_eq_left rfl] at this
      split_ifs at this
      · exact h2 this
      · exact h1 (by simpa using this)
    · have := congrFun (add_eq_left.1 e) ν
      rw [hu, ite_eq_left rfl] at this
      exact h1 this

/-! ### The lift of a form by one level -/

variable (h m k) in
/-- **The lift `𝓛(V)`** of the `1`-forms of `T^{(j+1)}` to `T^{(j)}` (Core, `def:chain-fields`),
face by face (`RelativeAverage.faceLift`). -/
def stepLift (j : ℕ) (V : Config N (nn h m k j)) :
    Form1 N (nn h m k (j + 1)) →ₗ[ℂ] Form1 N (nn h m k j) :=
  ∑ κ, ∑ y, faceLift V (up h m k j y) κ h ∘ₗ LinearMap.proj y ∘ₗ LinearMap.proj κ

/-- The lift of a form is the sum of the lifts of its values. -/
theorem stepLift_apply (V : Config N (nn h m k j)) (C : Form1 N (nn h m k (j + 1))) :
    stepLift h m k j V C = ∑ κ, ∑ y, faceLift V (up h m k j y) κ h (C κ y) := by
  simp only [stepLift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- `𝓛(V)C` lives on the faces between the blocks of the bonds where `C` is not `0`. -/
theorem exists_of_stepLift_apply_ne_zero (hj : j < k) {V : Config N (nn h m k j)}
    {C : Form1 N (nn h m k (j + 1))} {ν : Fin 4} {z : Site (nn h m k j)}
    (hz : stepLift h m k j V C ν z ≠ 0) : ∃ y, C ν y ≠ 0 ∧ Bm (up h m k j y) h z ∧
      Bm (up h m k j (y + unit _ ν)) h (z + unit _ ν) := by
  rw [stepLift_apply, Finset.sum_apply, Finset.sum_apply] at hz
  obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [Finset.sum_apply, Finset.sum_apply] at hκ
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ
  obtain ⟨rfl, hm, hp⟩ :=
    carriedByFace_faceLift (four_mul_add_two_le_nn h m k j hj) V _ κ (C κ y) ν z hy
  exact ⟨y, fun h0 ↦ hy (by rw [h0, map_zero]; rfl), hm, (bp_up_iff hj).1 hp⟩

/-- **`Q(V)𝓛(V)C = C`** (Core, `def:chain-fields`), where this holds on each face separately. -/
theorem Qstep_stepLift (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j) {V : Config N (nn h m k j)}
    {C : Form1 N (nn h m k (j + 1))} (hV : ∀ κ y, C κ y ≠ 0 → ∀ Z,
      Qlin V (up h m k j y) κ h (faceLift V (up h m k j y) κ h Z) = Z) :
    Qstep h m k j V (stepLift h m k j V C) = C := by
  funext κ y
  rw [Qstep_apply, stepLift_apply, map_sum, Finset.sum_eq_single_of_mem κ (Finset.mem_univ κ),
    map_sum, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
  · by_cases h0 : C κ y = 0
    · rw [h0, map_zero, map_zero]
    · exact hV κ y h0 _
  · exact fun y' _ hy' ↦ Qlin_up_eq_zero_of_carriedByFace hj hn V
      (carriedByFace_faceLift (by omega) V _ κ _) fun e ↦ hy' (Prod.mk.inj e).2
  · refine fun κ' _ hκ' ↦ ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun y' _ ↦ Qlin_up_eq_zero_of_carriedByFace hj hn V
      (carriedByFace_faceLift (by omega) V _ κ' _) fun e ↦ hκ' (Prod.mk.inj e).1

/-! ### The composite lift -/

variable (h m k) in
/-- **The composition of the lifts** from `T^{(j)}` down to `T^{(0)}`, at the successive averages of
`U` (Core, `def:chain-fields`). -/
def compLift (U : Config N (nn h m k 0)) : ∀ j, Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k 0)
  | 0 => LinearMap.id
  | j + 1 => compLift U j ∘ₗ stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j)

/-- The recursion of the composite lift. -/
theorem compLift_succ (U : Config N (nn h m k 0)) (j : ℕ) :
    compLift h m k U (j + 1) =
      compLift h m k U j ∘ₗ stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) :=
  rfl

/-- **The bonds where the composite lift lives.**  A family `P` of bonds of the levels which
contains, with a bond, the bonds of the face between its blocks contains the bonds where the lift of
a form on `P` is not `0`. -/
theorem of_compLift_apply_ne_zero {U : Config N (nn h m k 0)}
    {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z →
      Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    ∀ {C : Form1 N (nn h m k j)}, (∀ κ y, C κ y ≠ 0 → P j κ y) →
      ∀ {κ z}, compLift h m k U j C κ z ≠ 0 → P 0 κ z
  | 0, _, _, _, hC, _, _, hz => hC _ _ hz
  | j + 1, hj, hP, C, hC, _, _, hz =>
    of_compLift_apply_ne_zero (j := j) (by omega) (fun l hl ↦ hP l (by omega)) (fun κ y hy ↦ by
      obtain ⟨y', h0, hm, hp⟩ := exists_of_stepLift_apply_ne_zero (by omega) hy
      exact hP j (by omega) κ y' (hC κ y' h0) y hm hp) hz

/-- **`Q_j(U)` inverts the composite lift, and its averages of lower order live on the faces**
(Core, `def:chain-fields`, "the composition `I_c` thus satisfies"): for a form `C` on a family `P`
of bonds of the levels as in `of_compLift_apply_ne_zero`, at the faces of which `Q𝓛 = 1`, `Q_j(U)`
of the lift of `C` is `C`, and `Q_i(U)` of it, `i < j`, is `0` off `P`. -/
theorem Qcomp_compLift {U : Config N (nn h m k 0)}
    {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, 4 * h + 4 ≤ nn h m k l) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z →
      Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ Z,
      Qlin (Mpow h m k (fun _ ↦ True) logM U l) (up h m k l y) κ h
        (faceLift (Mpow h m k (fun _ ↦ True) logM U l) (up h m k l y) κ h Z) = Z) →
    ∀ {C : Form1 N (nn h m k j)}, (∀ κ y, C κ y ≠ 0 → P j κ y) →
      Qcomp h m k (fun _ ↦ True) logM U j (compLift h m k U j C) = C ∧
        ∀ i < j, ∀ κ z,
          Qcomp h m k (fun _ ↦ True) logM U i (compLift h m k U j C) κ z ≠ 0 → P i κ z
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, hj, hn, hP, hQ, C, hC => by
    have hC' : ∀ κ y, stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) C κ y ≠ 0 →
        P j κ y := fun κ y hy ↦ by
      obtain ⟨y', h0, hm, hp⟩ := exists_of_stepLift_apply_ne_zero (by omega) hy
      exact hP j (by omega) κ y' (hC κ y' h0) y hm hp
    obtain ⟨h1, h2⟩ := Qcomp_compLift (U := U) (P := P) (j := j) (by omega)
      (fun l hl ↦ hn l (by omega)) (fun l hl ↦ hP l (by omega)) (fun l hl ↦ hQ l (by omega)) hC'
    rw [compLift_succ, LinearMap.comp_apply]
    refine ⟨?_, fun i hi κ z hz ↦ ?_⟩
    · rw [Qcomp_succ, LinearMap.comp_apply, h1]
      exact Qstep_stepLift (by omega) (hn j (by omega)) fun κ y hy ↦
        hQ j (by omega) κ y (hC κ y hy)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi κ z hz
      · rw [h1] at hz
        exact hC' κ z hz

/-- **`Q𝓛 = 1` at the averages of a regular configuration** (Core, `def:chain-fields`): for a gauge
field `U` with small plaquettes and a small form `X` of matrices, both in the blocks of a bond of
`T^{(l+1)}`, the average over this bond at the `l`-th average of `e^{iX}U` inverts the lift.  The
bound `4h + 4 ≤ nn h m k i` holds on the lattices below the top of a sequence of domains
(`RetainedUnit.four_h_le_nn`). -/
theorem exists_Qlin_faceLift_Mpow_eq [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) : ∃ ε > 0, ∀ {m k l : ℕ}, l < k → (∀ i ≤ l, 4 * h + 4 ≤ nn h m k i) →
      ∀ (U : Config N (nn h m k 0)), IsGField G U → ∀ (X : Form1 N (nn h m k 0)) (κ : Fin 4)
        (y : Site (nn h m k (l + 1))),
      PlaqLeOnRegion h m k (RetainedUnit.cOf h m k y) (l + 1) κ U
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (l + 1)) →
      NormLeOnRegion h m k (RetainedUnit.cOf h m k y) (l + 1) κ X
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹) →
      ∀ Z, Qlin (Mpow h m k (fun _ ↦ True) logM (moveC U X) l) (up h m k l y) κ h
        (faceLift (Mpow h m k (fun _ ↦ True) logM (moveC U X) l) (up h m k l y) κ h Z) = Z := by
  obtain ⟨ε₁, hε₁, hlift⟩ := exists_Qlin_faceLift_eq N h
  obtain ⟨ε, hε, hreg⟩ := exists_Mpow_moveC_eq_on_boxBond G hG hh hε₁
  refine ⟨ε, hε, fun {m k l} hl hn U hU X κ y hP hX Z ↦ ?_⟩
  have hn2 : 4 * h + 2 ≤ nn h m k l := by have := hn l le_rfl; omega
  obtain ⟨-, hp, A', hA'⟩ := hreg hl hn U hU X κ y hP hX
  have hm := fun ν z hz ↦ (hA' ν z hz).1
  rw [Qlin_congr hn2 hm fun _ _ _ ↦ rfl, faceLift_congr hn2 hm]
  exact hlift _ A' (hn l le_rfl) _ κ
    (fun ν z _ ↦ G.unitary _ (RetainedRegionalRegularAverages.chartLevels_real hG h m k U hU l ν z))
    hp (fun ν z hz ↦ (hA' ν z hz).2) Z

end MultiscaleAverages

/-! ### Nested blocks -/

/-- **The blocks are nested**: a point `y` of `T^{(i)}` whose block meets the block of a point `y'`
of `T^{(j)}`, `i ≤ j`, in a fine site lies in the block of `y'`. -/
theorem _root_.CoreLean.Lattices.SeqDom.mem_Δ_of_mem_Δ (S : SeqDom) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ S.k) {x y y' : Tor (ellT S.L S.mT)} (hx : x ∈ S.TL 0) (hy : y ∈ S.TL i)
    (hy' : y' ∈ S.TL j) (hxy : x ∈ Δ S.L S.k S.mT i y) (hxy' : x ∈ Δ S.L S.k S.mT j y') :
    y ∈ Δ S.L S.k S.mT j y' := by
  obtain ⟨H, hH⟩ : Odd (S.L ^ (j - i)) := S.L_odd.pow
  have hsp : sp S.L S.k j = ((2 * H + 1 : ℕ) : ℝ) * sp S.L S.k i := by
    rw [sp_sub j (j - i) (by omega), hH, Nat.sub_sub_self hij]
  have hcell := cell_eq_biUnion (Lattices.sp_pos S.Lpos i) (M_pos S.Lpos i)
    (ellT_eq S.Lpos (hij.trans hj)) hsp hy'
  rw [Δ, hcell] at hxy'
  obtain ⟨y'', ⟨hT, hc⟩, hxy''⟩ := Set.mem_iUnion₂.1 hxy'
  obtain ⟨_, _, hu⟩ := S.unique_cell (hij.trans hj) hx
  rw [(hu y ⟨hy, hxy⟩).trans (hu y'' ⟨hT, hxy''⟩).symm]
  exact hc

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit RetainedInteriorStraddling
  RetainedInteriorParentChain

variable {S : SeqDom}

/-! ### The lift of a datum on a bond of the layers -/

variable (S) in
/-- **The lift `I_c`** (Core, `def:chain-fields`): a datum on a bond `c` of the layers, lifted
successively down to the fine lattice at the successive averages of `U`. -/
def bondLift (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    Mat →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  compLift (hS S) S.mT S.k U c.1.1 ∘ₗ bondSingle S c

variable (S) in
/-- **The bonds of `T^{(l)}` where the averages of the lift from `c` live**, `l ≤ j` for `c` of the
layer `j`: the bonds in the direction of `c` which join the block of `c_-` to the block of `c_+`,
with an end in `Ω_{l+1}` (in `Ω_j` for `l = j`). -/
def IsFaceBond (c : LBond S) (l : ℕ) (κ : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) : Prop :=
  κ = c.1.2.2 ∧ blockN S l z ⊆ blockN S c.1.1 (crd S c.1.1 c.1.2.1) ∧
    blockN S l (z + unit _ κ) ⊆ blockN S c.1.1 (crd S c.1.1 c.1.2.1 + unit _ c.1.2.2) ∧
    (levelPoint S l z ∈ S.Ω (min (l + 1) c.1.1) ∨
      levelPoint S l (z + unit _ κ) ∈ S.Ω (min (l + 1) c.1.1))

/-- The datum at `c` lives on a face bond of the level of `c`, `c` itself. -/
theorem isFaceBond_of_bondSingle_ne_zero (c : LBond S) {Z : Mat} {κ : Fin 4}
    {y : Site (nn (hS S) S.mT S.k c.1.1)} (hy : bondSingle S c Z κ y ≠ 0) :
    IsFaceBond S c c.1.1 κ y := by
  have hΩ := carriedByBondsMeeting_bondSingle c Z κ y hy
  rw [bondSingle_apply] at hy
  obtain rfl : κ = c.1.2.2 := by
    by_contra hκ
    exact hy (by rw [Pi.single_eq_of_ne hκ, Pi.zero_apply])
  obtain rfl : y = crd S c.1.1 c.1.2.1 := by
    by_contra hy'
    exact hy (by rw [Pi.single_eq_same, Pi.single_eq_of_ne hy'])
  refine ⟨rfl, subset_rfl, subset_rfl, ?_⟩
  rwa [min_eq_right (Nat.le_succ _)]

/-- The bonds of the face between the blocks of a face bond are face bonds. -/
theorem IsFaceBond.of_bm {c : LBond S} {l : ℕ} (hl : l < c.1.1) {κ : Fin 4}
    {y : Site (nn (hS S) S.mT S.k (l + 1))} (hy : IsFaceBond S c (l + 1) κ y)
    {z : Site (nn (hS S) S.mT S.k l)} (hz : Bm (up (hS S) S.mT S.k l y) (hS S) z)
    (hz' : Bm (up (hS S) S.mT S.k l (y + unit _ κ)) (hS S) (z + unit _ κ)) :
    IsFaceBond S c l κ z := by
  have hlk : l < S.k := hl.trans_le c.2.1
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have key {y : Site (nn (hS S) S.mT S.k (l + 1))} {z : Site (nn (hS S) S.mT S.k l)}
      (hz : Bm (up (hS S) S.mT S.k l y) (hS S) z) :
      blockN S l z ⊆ blockN S (l + 1) y ∧
        (levelPoint S (l + 1) y ∈ S.Ω (l + 1) → levelPoint S l z ∈ S.Ω (l + 1)) := by
    refine ⟨blockN_subset_blockN_of_mem_regB S hlk ⟨_, hz, (ofs_rep _ _ _).symm⟩, fun hy ↦ ?_⟩
    rw [← ofs_rep (up (hS S) S.mT S.k l y) (hS S) z]
    exact (levelPoint_ofs_up_mem_Ω_succ_iff S hlk y hz).2 hy
  have hΩ : S.Ω (min (l + 1 + 1) c.1.1) ⊆ S.Ω (l + 1) := S.Ω_anti (by omega)
  refine ⟨h1, (key hz).1.trans h2, (key hz').1.trans h3, ?_⟩
  rw [min_eq_left (Nat.succ_le_of_lt hl)]
  exact h4.imp (fun h ↦ (key hz).2 (hΩ h)) fun h ↦ (key hz').2 (hΩ h)

/-- The fine sites of the block `Δ(y)` of a point of the torus are those of the block of its site.
-/
theorem ef_mem_Δy_iff {j : ℕ} {y : Tor (ellT S.L S.mT)} {w : Site (nn (hS S) S.mT S.k j)}
    (hy : levelPoint S j w = y) (x : Site (SequenceAverages.N0 S)) :
    S.ef x ∈ S.Δy (j, y) ↔ x ∈ blockN S j w := by
  subst hy
  rw [mem_Δy, Δ, mem_cell, ← dist_eq_norm]
  exact and_iff_left (S.ef_mem_TL0 x)

/-- **The lift `I_c` lives on the bonds which join the two blocks of `c`** (Core,
`def:chain-fields`, "zero inside each block"). -/
theorem bondLift_apply_ne_zero {U : Config N (SequenceAverages.N0 S)} {c : LBond S} {Z : Mat}
    {i : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : bondLift S U c Z i x ≠ 0) :
    i = c.1.2.2 ∧ S.ef x ∈ S.Δy (c.1.1, c.1.2.1) ∧
      S.bend 0 (S.ef x) i ∈ S.Δy (c.1.1, S.bend c.1.1 c.1.2.1 c.1.2.2) := by
  have h := of_compLift_apply_ne_zero (P := IsFaceBond S c) c.2.1
    (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz')
    (fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero c hy) hx
  have hself (w : Site (SequenceAverages.N0 S)) : w ∈ blockN S 0 w := by
    change dist (S.ef w) (S.ef w) ≤ _
    rw [dist_self]
    exact (half_pos (Lattices.sp_pos S.Lpos 0)).le
  have hc := levelPoint_crd S c.2.1 c.2.2.1
  refine ⟨h.1, (ef_mem_Δy_iff hc x).2 (h.2.1 (hself _)), ?_⟩
  rw [← SFBounds.ef_add_unit]
  refine (ef_mem_Δy_iff ?_ _).2 (h.2.2.1 (hself _))
  rw [levelPoint_step S c.2.1, hc, SFBounds.bend_eq_step]

/-- The lift `I_c` vanishes off the bonds `𝖡_c` in and between the blocks of `c`. -/
theorem bondLift_apply_eq_zero {U : Config N (SequenceAverages.N0 S)} {c : LBond S} (Z : Mat)
    {i : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : (S.ef x, i) ∉ S.Bc c.1.1 c.1.2.1 c.1.2.2) :
    bondLift S U c Z i x = 0 := by
  by_contra h
  obtain ⟨-, h1, h2⟩ := bondLift_apply_ne_zero h
  exact hx ⟨Or.inl h1, Or.inr h2⟩

/-- **`Q I_c Z = 1_c Z` on the layers up to that of `c`**, where `Q𝓛 = 1` on the faces of the
successive lifts. -/
theorem Qseq_bondLift_of_le [DecidableEq (LBond S)] {U : Config N (SequenceAverages.N0 S)}
    {c : LBond S} (hU : ∀ l < c.1.1, ∀ κ y, IsFaceBond S c (l + 1) κ y → ∀ Z,
      Qlin (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U l) (up (hS S) S.mT S.k l y) κ (hS S)
        (faceLift (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM U l) (up (hS S) S.mT S.k l y) κ (hS S)
          Z) = Z) (Z : Mat) {b : LBond S} (hb : b.1.1 ≤ c.1.1) :
    Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) b = (Pi.single c Z : LBond S → Mat) b := by
  obtain ⟨h1, h2⟩ := Qcomp_compLift (P := IsFaceBond S c) c.2.1
    (fun l hl ↦ four_h_le_nn S (hl.trans_le c.2.1))
    (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz') hU
    (fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero (Z := Z) c hy)
  refine Qseq_apply_of_Qcomp_eq_bondSingle h1 (fun i hi κ z hz ↦ ?_) hb
  simpa only [min_eq_left (Nat.succ_le_of_lt hi)] using (h2 i hi κ z hz).2.2.2

variable (S) in
/-- The lifts `I_c` of all bonds of the layers together, `ν ↦ ∑ c, I_c ν(c)`; its transpose has the
value `I_c^*J` at `c`. -/
def bondLiftSum (U : Config N (SequenceAverages.N0 S)) :
    (LBond S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  ∑ c : LBond S, bondLift S U c ∘ₗ LinearMap.proj c

/-- The lift of the function with the value `Z` at `c` and `0` elsewhere is `I_c Z`. -/
theorem bondLiftSum_single [DecidableEq (LBond S)] (U : Config N (SequenceAverages.N0 S))
    (c : LBond S) (Z : Mat) : bondLiftSum S U (Pi.single c Z) = bondLift S U c Z := by
  simp only [bondLiftSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, map_zero], Pi.single_eq_same]

/-- The pairing of the functions on the layers with a function with one value. -/
theorem pairLB_single [NeZero N] [DecidableEq (LBond S)] (μ : LBond S → Mat) (c : LBond S)
    (Z : Mat) : pairLB S N μ (Pi.single c Z) = ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * Z) := by
  rw [WalkFamilies.pairLB_apply', Finset.sum_eq_single_of_mem c (Finset.mem_univ c)
    fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero]; simp [ntr], Pi.single_eq_same]

/-- The pairing with `I_c Z` reads a form on the bonds in and between the blocks of `c`. -/
theorem pairForm1_bondLift_congr {U : Config N (SequenceAverages.N0 S)}
    {J J' : Form1 N (SequenceAverages.N0 S)} {c : LBond S} (Z : Mat)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → J i x = J' i x) :
    ConcretePairing.pairForm1 (PairConcrete.aC S) J (bondLift S U c Z) =
      ConcretePairing.pairForm1 (PairConcrete.aC S) J' (bondLift S U c Z) := by
  rw [ConcretePairing.pairForm1_apply', ConcretePairing.pairForm1_apply']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2
  · rw [hJ i x hx]
  · rw [bondLift_apply_eq_zero Z hx, mul_zero, mul_zero]

/-- **`I_c^*Q^*ν = ν(c)`** (Core, the proof of `lem:cut-source`), for a form `J` which is `Q^*ν` in
and between the blocks of `c`, where `Q I_c Z = 1_c Z`. -/
theorem transpose_bondLiftSum_apply_eq [NeZero N] {U : Config N (SequenceAverages.N0 S)}
    {c : LBond S} (hc : ∀ Z, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c = Z ∧
      ∀ c' ≠ c, Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c' = 0)
    {J : Form1 N (SequenceAverages.N0 S)} {ν : LBond S → Mat}
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 →
      J i x = QseqStar S (fun _ ↦ True) logM U ν i x) :
    WalkLocal.retainedNestedLayerTranspose (bondLiftSum S U) J c = ν c := by
  classical
  refine WalkFamilies.eq_of_ntr_mul fun Z ↦ ?_
  have hac : ((c.ac ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (LBond.ac_pos c) 4).ne'
  have hQ : Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) = Pi.single c Z := by
    funext b
    rcases eq_or_ne b c with rfl | hb
    · rw [(hc Z).1, Pi.single_eq_same]
    · rw [(hc Z).2 b hb, Pi.single_eq_of_ne hb]
  refine mul_left_cancel₀ hac ?_
  rw [ntr_mul_comm Z, ntr_mul_comm Z, ← pairLB_single,
    ← pairLB_single, WalkLocal.retainedNestedLayerTranspose, ConcretePairing.transpose_spec,
    bondLiftSum_single, pairForm1_bondLift_congr Z hJ, QseqStar_spec, hQ]

/-! ### The lift at a regular configuration -/

/-- **`Q I_c Z = 1_c Z`** at a regular configuration, at a fixed constant `a` (Core,
`def:chain-fields`): for `𝐔 = e^{iX}U` with a `G`-valued `U` with the bounds `eq:base-setting` on a
set `𝒩` of sites which contains the blocks of `c`, with a constant `α ≤ a`, and a form `X` of
matrices with `L^{j(c)}‖X‖ ≤ a` on the bonds in and between the blocks of `c`.  The complex
configurations of `eq:base-setting-complex` have such an `X`, with values in `𝔤ᶜ`, and `X = 0`
is the real case.  The Core states the identity for every bond `c`, which is too strong: a bond `c'`
of a coarser layer with `c` in or between its blocks reads the datum (`Qseq_one_bondLift_ne_zero`).
Such bonds are excluded here. -/
def HasBondLift {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (a : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ i x, U i x ∈ G.carrier) →
    ∀ (𝒩 : Set (Site (SequenceAverages.N0 S))) (α : ℝ), 0 ≤ α → α ≤ a →
      WalkLocal.RetainedBaseFieldBounds hG 𝒩 U α →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ 𝒩 →
      (∀ i x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
        S.ef (x + unit _ i) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
          (S.L : ℝ) ^ c.1.1 * ‖X i x‖ ≤ a) →
      (∀ c' : LBond S, c.1.1 < c'.1.1 →
        ¬(c.1.2.1 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2 ∧
          S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2)) →
      ∀ Z, Qseq S (fun _ ↦ True) logM (moveC U X) (bondLift S (moveC U X) c Z) c = Z ∧
        ∀ c' ≠ c, Qseq S (fun _ ↦ True) logM (moveC U X) (bondLift S (moveC U X) c Z) c' = 0

/-- The identity at a constant gives it at the smaller ones. -/
theorem HasBondLift.mono {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} {a a' : ℝ}
    (h : HasBondLift hG L a) (ha : a' ≤ a) : HasBondLift hG L a' :=
  fun S hSL hRM U hU 𝒩 α hα hαa hb X c hc hX ↦ h S hSL hRM U hU 𝒩 α hα (hαa.trans ha) hb X c hc
    fun i x hx hx' ↦ (hX i x hx hx').trans ha

/-- The average at a bond `c'` of a layer does not read the lift from a bond `c` of the same or a
finer layer whose two ends do not both lie in the blocks of `c'`. -/
theorem Qseq_bondLift_eq_zero [NeZero N] {U : Config N (SequenceAverages.N0 S)} {c c' : LBond S}
    (hcc' : c.1.1 ≤ c'.1.1) (h : ¬(c.1.2.1 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2 ∧
      S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2)) (Z : Mat) :
    Qseq S (fun _ ↦ True) logM U (bondLift S U c Z) c' = 0 := by
  rw [Qseq_congr_Bc (B := 0) c' fun i x hx ↦ ?_, map_zero, Pi.zero_apply]
  by_contra h0
  obtain ⟨-, h1, h2⟩ := bondLift_apply_ne_zero h0
  have hT := S.bend_mem c.2.2.1 c.1.2.2
  have hT' := S.bend_mem c'.2.2.1 c'.1.2.2
  have key {x y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL c.1.1) (hx : x ∈ S.Δy (c.1.1, y))
      (hx' : x ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2) :
      y ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2 := by
    rw [S.mem_Δy] at hx
    have hy0 := SFBounds.T_zero_of_mem S hy
    refine hx'.imp (fun h ↦ ?_) fun h ↦ ?_ <;> rw [S.mem_Δy] at h ⊢
    · exact ⟨S.mem_Δ_of_mem_Δ hcc' c'.2.1 hx.2 hy c'.2.2.1 hx.1 h.1, hy0⟩
    · exact ⟨S.mem_Δ_of_mem_Δ hcc' c'.2.1 hx.2 hy hT' hx.1 h.1, hy0⟩
  exact h ⟨key c.2.2.1 h1 hx.1, key hT h2 hx.2⟩

/-- The fine sites below a face bond of `c` lie in the blocks of `c`. -/
theorem IsFaceBond.ef_img_mem_blocks {c : LBond S} {l : ℕ} (hl : l ≤ S.k) {κ : Fin 4}
    {y : Site (nn (hS S) S.mT S.k l)} (hy : IsFaceBond S c l κ y) {x : Fin 4 → ℤ}
    (hx : Rg (hS S) l κ 0 x) :
    S.ef (img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (RetainedUnit.cOf (hS S) S.mT S.k y) l 0)
      0 x) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 := by
  have hc := levelPoint_crd S c.2.1 c.2.2.1
  exact img_mem_of_blocks S hl (Q := S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2)
    (hy.2.1.trans fun x hx ↦ .inl ((ef_mem_Δy_iff hc x).2 hx))
    (hy.2.2.1.trans fun x hx ↦ .inr ((ef_mem_Δy_iff
      (by rw [levelPoint_step S c.2.1, hc, SFBounds.bend_eq_step]) x).2 hx)) hx

/-- **The plaquettes of a regular configuration in the blocks of the face bonds of `c`**: with the
bounds `eq:base-setting` at the constant `α` on a set which contains the blocks of `c`, they are at
most `αL² L^{-2(l+1)}` in the blocks of a face bond of the level `l + 1`. -/
theorem IsFaceBond.plaqLeOnRegion {G : GaugeGroup N} {hG : G.LieInput}
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {U : Config N (SequenceAverages.N0 S)}
    {𝒩 : Set (Site (SequenceAverages.N0 S))} {α : ℝ} (hα : 0 ≤ α)
    (hb : WalkLocal.RetainedBaseFieldBounds hG 𝒩 U α) {c : LBond S}
    (hc𝒩 : S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ 𝒩) {l : ℕ} (hl : l < c.1.1) {κ : Fin 4}
    {y : Site (nn (hS S) S.mT S.k (l + 1))} (hy : IsFaceBond S c (l + 1) κ y) :
    PlaqLeOnRegion (hS S) S.mT S.k (RetainedUnit.cOf (hS S) S.mT S.k y) (l + 1) κ U
      (α * (S.L : ℝ) ^ 2 * (((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (l + 1)) := by
  have hlk : l < S.k := hl.trans_le c.2.1
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 S.Lpos) 2
  -- the blocks of `c` lie in `Ω_{j-1}`
  have hQ : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
      x ∈ 𝒩 ∩ S.toDomSeq.Ω (c.1.1 - 1) := fun x hx ↦ by
    refine ⟨hc𝒩 hx, S.mem_toDomSeq_Ω.2 (S.layer_bonds_i_four hRM c.2.1
      (BlockFormDirichlet.LayerBump.center_mem_layer S c) ?_)⟩
    have ha := Lattices.sp_pos (k := S.k) S.Lpos c.1.1
    have hbd := S.dist_bend c.1.1 c.1.2.1 c.1.2.2
    have hx' : dist (S.ef x) c.1.2.1 ≤ 3 / 2 * sp S.L S.k c.1.1 ∧
        dist (S.ef x) (S.bend c.1.1 c.1.2.1 c.1.2.2) ≤ 3 / 2 * sp S.L S.k c.1.1 := by
      rcases hx with hx | hx <;> have hd := S.mem_Δ_dist hx
      · exact ⟨by linarith, (dist_triangle _ c.1.2.1 _).trans (by linarith)⟩
      · rw [dist_comm] at hbd
        exact ⟨(dist_triangle _ (S.bend c.1.1 c.1.2.1 c.1.2.2) _).trans (by linarith),
          by linarith⟩
    unfold BlockFormDirichlet.LayerBump.center
    split_ifs
    · exact hx'.1.trans (by linarith)
    · exact hx'.2.trans (by linarith)
  have hP := (hb (c.1.1 - 1) ((Nat.sub_le _ _).trans c.2.1)).1.plaqLeOnRegion fun hx ↦
    hQ _ (hy.ef_img_mem_blocks (Nat.succ_le_of_lt hlk) hx)
  refine hP.mono ?_
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hη := Lattices.eta_pos (k := S.k) S.Lpos
  have hsp (i : ℕ) : (a0 S / sp S.L S.k i) ^ 2 = ((S.L : ℝ) ^ 2)⁻¹ ^ i := by
    have : (0 : ℝ) < S.L := Nat.cast_pos.2 S.Lpos
    rw [a0, sp, div_mul_cancel_right₀ hη.ne', inv_pow, inv_pow, pow_right_comm]
  rw [hsp, ← L_eq, mul_assoc, pow_succ' _ l, mul_inv_cancel_left₀ hL0.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hL1) (by omega)) hα

/-- **A small form in the blocks of the face bonds of `c`**: if `L^{j(c)}‖X‖ ≤ t` on the bonds in
and between the blocks of `c`, then `‖X‖ ≤ tL^{-(l+1)}` in the blocks of a face bond of the level
`l + 1 ≤ j(c)`. -/
theorem IsFaceBond.normLeOnRegion {X : Form1 N (SequenceAverages.N0 S)} {t : ℝ} (ht : 0 ≤ t)
    {c : LBond S} (hX : ∀ i x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
      S.ef (x + unit _ i) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → (S.L : ℝ) ^ c.1.1 * ‖X i x‖ ≤ t)
    {l : ℕ} (hl : l < c.1.1) {κ : Fin 4} {y : Site (nn (hS S) S.mT S.k (l + 1))}
    (hy : IsFaceBond S c (l + 1) κ y) :
    NormLeOnRegion (hS S) S.mT S.k (RetainedUnit.cOf (hS S) S.mT S.k y) (l + 1) κ X
      (t * (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  refine (NormLeOnRegion.of_mul_norm_le (Q := S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2)
    (pow_pos (zero_lt_one.trans_le hL) _) hX fun hx ↦
      hy.ef_img_mem_blocks (Nat.succ_le_of_lt (hl.trans_le c.2.1)) hx).mono ?_
  rw [← L_eq]
  gcongr
  exact hl

/-- **`Q I_c Z = 1_c Z`** (Core, `def:chain-fields`), for `L ≥ 3` and a constant `a > 0` which
depends on `L` and `G` only. -/
theorem exists_hasBondLift [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) : ∃ a > 0, HasBondLift hG L a := by
  classical
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨ε, hε, hlift⟩ := exists_Qlin_faceLift_Mpow_eq G G.isClosed_mats hh
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨ε / (L : ℝ) ^ 2, div_pos hε hL0,
    fun S hSL hRM U hU 𝒩 α hα hαa hb X c hc𝒩 hX hc' Z ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have hle : ∀ b : LBond S, b.1.1 ≤ c.1.1 →
      Qseq S (fun _ ↦ True) logM (moveC U X) (bondLift S (moveC U X) c Z) b =
        (Pi.single c Z : LBond S → Mat) b := fun b hbc ↦ by
    refine Qseq_bondLift_of_le (fun l hl κ y hy ↦ ?_) Z hbc
    refine hlift (hl.trans_le c.2.1) (fun i hi ↦ four_h_le_nn S (by have := c.2.1; omega)) U hU X
      κ y ((hy.plaqLeOnRegion hRM hα hb hc𝒩 hl).mono ?_)
      ((hy.normLeOnRegion (div_pos hε hL0).le hX hl).mono ?_)
    · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hL0).1 hαa) (by positivity)
    · exact mul_le_mul_of_nonneg_right (div_le_self hε.le (one_le_pow₀ (Nat.one_le_cast.2
        S.Lpos))) (by positivity)
  refine ⟨by rw [hle c le_rfl, Pi.single_eq_same], fun c' hne ↦ ?_⟩
  rcases le_or_gt c'.1.1 c.1.1 with h | h
  · rw [hle c' h, Pi.single_eq_of_ne hne]
  · exact Qseq_bondLift_eq_zero h.le (hc' c' h) Z

/-! ### The condition on the coarser bonds -/

/-- A point of `T^{(j)}` in the blocks of a bond of `T^{(j+1)}` lies in the box of the bond. -/
theorem bm_or_bp_of_mem_blocks {j : ℕ} (hj : j < S.k) {y : Site (nn (hS S) S.mT S.k (j + 1))}
    {μ : Fin 4} {z : Site (nn (hS S) S.mT S.k j)}
    (hz : levelPoint S j z ∈ S.blocks (j + 1) (levelPoint S (j + 1) y) μ) :
    Bm (up (hS S) S.mT S.k j y) (hS S) z ∨ Bp (up (hS S) S.mT S.k j y) (hS S) μ z := by
  obtain ⟨d, hd, hz'⟩ := parent_offset S hj z
  have hp : Bm (up (hS S) S.mT S.k j (parent S j z)) (hS S) z := by
    have := bm_ofs (y := up (hS S) S.mT S.k j (parent S j z))
      (four_mul_add_two_le_nn _ _ _ _ hj) hd
    rwa [← hz'] at this
  obtain ⟨_, _, hu⟩ := S.unique_cell (Nat.succ_le_of_lt hj)
    (SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.le z))
  have key {y' : Site (nn (hS S) S.mT S.k (j + 1))}
      (h : levelPoint S j z ∈ S.Δy (j + 1, levelPoint S (j + 1) y')) : parent S j z = y' :=
    RetainedGauge.levelPoint_injective S (j + 1) ((hu _ ⟨levelPoint_mem_lattice S hj _,
      parent_cell S hj z⟩).trans (hu _ ⟨levelPoint_mem_lattice S hj _, (S.mem_Δy.1 h).1⟩).symm)
  rw [bp_up_iff hj]
  refine hz.imp (fun h ↦ (key h).subst (motive := fun y ↦ Bm (up _ _ _ j y) _ z) hp) fun h ↦ ?_
  rw [SFBounds.bend_eq_step, ← levelPoint_step S hj] at h
  exact (key h).subst (motive := fun y ↦ Bm (up _ _ _ j y) _ z) hp

/-- **The average at the trivial configuration does not vanish on a datum at one bond in the blocks
of a bond of the next level** in the same direction: some of the straight paths of the mean
transport pass through the bond, and each of them gives the same positive multiple of the datum. -/
theorem Qstep_one_ne_zero {h m k j : ℕ} {μ : Fin 4} {y : Site (nn h m k (j + 1))}
    {w : Site (nn h m k j)} (hn : 4 * h + 4 ≤ nn h m k j) (hw : BoxBond (up h m k j y) h μ μ w)
    {A : Form1 N (nn h m k j)} {Z : Mat} (hZ : Z ≠ 0) (hA : ∀ z, A μ z = if z = w then Z else 0) :
    Qstep h m k j 1 A μ y ≠ 0 := fun h0 ↦ by
  have hsum := sq_smul_Qstep_one_apply A μ y
  rw [Pi.smul_apply, Pi.smul_apply, h0, smul_zero, eq_comm, smul_eq_zero_iff_right
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))), ← Finset.sum_product'] at hsum
  simp only [hA] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero,
    or_iff_left hZ, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hsum
  obtain ⟨hv, hv'⟩ := box_bond hn hw
  set v := rep (up h m k j y) h w with hvdef
  -- the straight path through `w` starts at the point `x` of the block
  obtain ⟨x, hx⟩ := offP_surj h (v := Function.update v μ (min (v μ) h)) fun σ ↦ by
    have h1 := hv σ
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Function.update_self]
      simp only [loD, hiD] at h1
      omega
    · simpa [Function.update_of_ne hσ, loD, hiD, hσ] using h1
  refine hsum (x := (x, (v μ - min (v μ) h).toNat)) (Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_range.2 ?_⟩) ?_
  · have := (hv' μ).2
    simp only [hiD, Pi.add_apply, Pi.single_eq_same, or_self, ite_true] at this
    omega
  · rw [← natCast_zsmul, ← ofs_add_single, hx, Int.toNat_of_nonneg (by omega)]
    refine (congrArg (ofs _) (funext fun σ ↦ ?_)).trans (ofs_rep (up h m k j y) h w)
    by_cases hσ : σ = μ
    · subst hσ
      simp [hvdef]
    · simp [Function.update_of_ne hσ, Pi.single_eq_of_ne hσ, hvdef]

/-- **`Q I_c Z = 1_c Z` fails for a bond `c` in the blocks of a bond `c'` of the next layer** (Core,
`def:chain-fields`, where it is stated for every bond `c`): at `U = 1` the average at a bond `c'` in
the direction of `c` does not vanish on `I_c Z`, `Z ≠ 0`.  Such `c'` occur at the boundary of
`Ω_{j+1}`: one end of `c'` lies outside `Ω_{j+1}`, and the bonds `c` inside the block of that end
belong to the layer `j` when they have an end in `Ω_j`. -/
theorem Qseq_one_bondLift_ne_zero {c c' : LBond S} (hj : c'.1.1 = c.1.1 + 1)
    (hμ : c'.1.2.2 = c.1.2.2) (h1 : c.1.2.1 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2)
    (h2 : S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ S.blocks c'.1.1 c'.1.2.1 c'.1.2.2) {Z : Mat}
    (hZ : Z ≠ 0) : Qseq S (fun _ ↦ True) logM 1 (bondLift S 1 c Z) c' ≠ 0 := by
  have hlog : LogM ((1 : GLN) : Mat) = 0 := by rw [Units.val_one, LogM_one]
  obtain ⟨ε, hε, hlift⟩ := exists_Qlin_faceLift_eq N (hS S)
  have hQ : Qcomp (hS S) S.mT S.k (fun _ ↦ True) logM 1 c.1.1 (bondLift S 1 c Z) =
      bondSingle S c Z :=
    (Qcomp_compLift (P := IsFaceBond S c) c.2.1 (fun l hl ↦ four_h_le_nn S (hl.trans_le c.2.1))
      (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz')
      (fun l hl κ y _ ↦ by
        have h0 := hlift 1 0 (four_h_le_nn S (hl.trans_le c.2.1)) (up (hS S) S.mT S.k l y) κ
          (fun _ _ _ ↦ by simp) (fun μ' ν' z _ ↦ by
            rw [plaq_eq]
            simpa [SupportCont.hs_zero] using hε.le) fun _ _ _ ↦ by simpa using hε.le
        rw [Mpow_one hlog]
        rwa [RelativeAverage.moveC_zero] at h0)
      (fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero c hy)).1
  obtain ⟨⟨j', y', μ'⟩, hc'⟩ := c'
  obtain rfl : j' = c.1.1 + 1 := hj
  obtain rfl : μ' = c.1.2.2 := hμ
  have hjk : c.1.1 < S.k := hc'.1
  have hy' : levelPoint S (c.1.1 + 1) (crd S (c.1.1 + 1) y') = y' :=
    levelPoint_crd S hc'.1 hc'.2.1
  have hc := levelPoint_crd S c.2.1 c.2.2.1
  change Qcomp (hS S) S.mT S.k (fun _ ↦ True) logM 1 (c.1.1 + 1) (bondLift S 1 c Z) c.1.2.2
    (crd S (c.1.1 + 1) y') ≠ 0
  rw [Qcomp_succ, LinearMap.comp_apply, hQ, Mpow_one hlog]
  refine Qstep_one_ne_zero (four_h_le_nn S hjk) (w := crd S c.1.1 c.1.2.1)
    ⟨bm_or_bp_of_mem_blocks hjk ?_, bm_or_bp_of_mem_blocks hjk ?_⟩ hZ fun z ↦ ?_
  · rw [hy', hc]
    exact h1
  · rw [hy', levelPoint_step S c.2.1, hc, ← SFBounds.bend_eq_step]
    exact h2
  · rw [bondSingle_apply, Pi.single_eq_same, Pi.single_apply]

end SequenceOperators

end CoreLean
