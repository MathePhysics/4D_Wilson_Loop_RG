module

public import CoreLean.SFBoxGeom
public import CoreLean.WalkLift

@[expose] public section

/-! The integer-lattice chart for the retained interior Schauder estimate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SequenceAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "Zp" => (Fin 4 → ℤ)

/-- A point of the integer cube projects into the torus cube. -/
theorem schauder_cast_in_cube {n : ℕ} [NeZero n] (y : Site n) {z : Zp} {R : ℕ}
    (hz : InteriorSchauder.InQ (SFBox.xbar y) (2 * (R : ℤ)) z) :
    Blocks.dinf (SFBox.castS z) y ≤ R := by
  refine Finset.sup_le fun i _ => ?_
  have h := hz i
  have hAbs : (z i - SFBox.xbar y i).natAbs ≤ R := by
    have hi : |z i - SFBox.xbar y i| ≤ (R : ℤ) := by omega
    exact_mod_cast (show ((z i - SFBox.xbar y i).natAbs : ℤ) ≤ R by
      rwa [Int.natCast_natAbs])
  have he : SFBox.castS z i - y i = ((z i - SFBox.xbar y i : ℤ) : ZMod n) := by
    simp [SFBox.castS, SFBox.xbar]
  rw [he]
  exact (Blocks.cd_intCast_le _).trans hAbs

/-- The centered representative of each site of the torus cube belongs
to the corresponding integer cube. -/
theorem schauder_lift_in_cube {n : ℕ} [NeZero n] {y x : Site n} {R : ℕ}
    (hx : Blocks.dinf x y ≤ R) :
    InteriorSchauder.InQ (SFBox.xbar y) (2 * (R : ℤ)) (liftZ (SFBox.xbar y) x) := by
  intro i
  have h := (Blocks.cd_le_dinf x y i).trans hx
  simp only [liftZ, SFBox.xbar, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel_left]
  change (x i - y i).valMinAbs.natAbs ≤ R at h
  have hi : ((x i - y i).valMinAbs.natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs] at hi
  omega

theorem schauder_cast_lift {n : ℕ} [NeZero n] (y x : Site n) :
    SFBox.castS (liftZ (SFBox.xbar y) x) = x :=
  proj_liftZ _ x

/-- Projecting and lifting back is the identity within the chosen chart. -/
theorem schauder_lift_cast {n : ℕ} [NeZero n] {y : Site n} {z : Zp} {R : ℕ}
    (hz : InteriorSchauder.InQ (SFBox.xbar y) (2 * (R : ℤ)) z) (hRoom : 2 * R < n) :
    liftZ (SFBox.xbar y) (SFBox.castS (n := n) z) = z := by
  funext i
  simp only [liftZ, SFBox.castS, ← Int.cast_sub]
  have hi := hz i
  have ⟨hlo, hhi⟩ := abs_le.mp (show |z i - SFBox.xbar y i| ≤ (R : ℤ) by omega)
  rw [Blocks.valMinAbs_intCast (by omega) (by omega)]
  ring

private theorem schauder_d1_cast {n : ℕ} [NeZero n] (z z' : Zp)
    (hRoom : ∀ i, 2 * (z' i - z i).natAbs < n) :
    Blocks.d1 (SFBox.castS (n := n) z) (SFBox.castS z') =
      ∑ i, (z' i - z i).natAbs := by
  unfold Blocks.d1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Blocks.cd_sub_comm]
  simp only [SFBox.castS, ← Int.cast_sub]
  exact Blocks.cd_intCast_eq (by have := hRoom i; omega)

section Paths

variable {n N : ℕ} [NeZero n]

private def schauderStepSign (b : Bool) : ℤ := if b then 1 else -1

private theorem schauder_cast_step (z : Zp) (i : Fin 4) (b : Bool) :
    SFBox.castS (z + schauderStepSign b • e4 i) =
      (⟨SFBox.castS z, i, b⟩ : Bond n).plus := by
  cases b
  · simpa only [schauderStepSign, Bool.false_eq_true, ite_false, neg_smul, one_smul,
      ← sub_eq_add_neg, Bond.plus] using SFBox.castS_sub_e4 (n := n) z i
  · simpa only [schauderStepSign, ite_true, one_smul, Bond.plus] using
      SFBox.castS_add_e4 (n := n) z i

/-- The signed steps of an integer path projected onto the fine torus. -/
def schauderProjectPath (s : Zp) : Zp → List (Fin 4) → List (Bond n)
  | _, [] => []
  | z, i :: l => ⟨SFBox.castS z, i, decide (0 ≤ s i)⟩ ::
      schauderProjectPath s (z + s i • e4 i) l

@[simp] theorem schauder_project_path_length (s z : Zp) (l : List (Fin 4)) :
    (schauderProjectPath (n := n) s z l).length = l.length := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => simp only [schauderProjectPath, List.length_cons, ih]

private theorem schauder_signed_step (s : Zp) (i : Fin 4) (h : s i = 1 ∨ s i = -1) :
    schauderStepSign (decide (0 ≤ s i)) = s i := by
  rcases h with h | h <;> rw [h] <;> decide

theorem schauder_project_path_spec (s : Zp) (z : Zp) (l : List (Fin 4))
    (h : InteriorSchauder.WalkIn s (fun _ i => s i = 1 ∨ s i = -1) z l) :
    IsPath (SFBox.castS z) (schauderProjectPath (n := n) s z l) ∧
      pend (SFBox.castS z) (schauderProjectPath (n := n) s z l) =
        SFBox.castS (InteriorSchauder.walkEnd s z l) ∧
      (schauderProjectPath (n := n) s z l).length = l.length := by
  induction l generalizing z with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨hs, hTail⟩ := h
    have he := schauder_cast_step (n := n) z i (decide (0 ≤ s i))
    rw [schauder_signed_step s i hs] at he
    obtain ⟨hp, hEnd, hLen⟩ := ih _ hTail
    simp only [schauderProjectPath, IsPath, List.length_cons, pend,
      InteriorSchauder.walkEnd, ← he, hLen, true_and, and_true]
    exact ⟨hp, hEnd⟩

/-- A short integer shortest path projects to a torus shortest path. -/
theorem schauder_project_shortest {z z' : Zp} {l : List (Fin 4)}
    (hl : InteriorSchauder.IsShortest z z' l) (hRoom : 2 * l.length < n) :
    IsShortest (SFBox.castS z) (SFBox.castS z')
      (schauderProjectPath (n := n) (InteriorSchauder.sgnv z z') z l) := by
  let s := InteriorSchauder.sgnv z z'
  have hSigns : InteriorSchauder.WalkIn s (fun _ i => s i = 1 ∨ s i = -1) z l := by
    let R : ℤ := (l.length : ℤ) * 2
    have hz : InteriorSchauder.InQ z R z := by
      intro i
      simp only [sub_self, abs_zero, mul_zero, R]
      positivity
    have hz' : InteriorSchauder.InQ z R z' := by
      intro i
      have h := List.count_le_length (a := i) (l := l)
      rw [hl i] at h
      have hi : ((z' i - z i).natAbs : ℤ) ≤ (l.length : ℤ) := by exact_mod_cast h
      rw [Int.natCast_natAbs] at hi
      dsimp only [R]
      omega
    refine InteriorSchauder.WalkIn.mono (fun _ i h => ?_) l z
      (InteriorSchauder.walk_inQ hl hz hz')
    rcases InteriorSchauder.sgnv_cases z z' i with ha | hb | hz
    · exact Or.inl ha
    · exact Or.inr hb
    · exact (h.2.2 hz).elim
  obtain ⟨hp, hend, hlen⟩ := schauder_project_path_spec (n := n) s z l hSigns
  refine ⟨hp, hend.trans (congrArg SFBox.castS (InteriorSchauder.walkEnd_shortest hl)), ?_⟩
  rw [hlen, schauder_d1_cast]
  · exact InteriorSchauder.length_of_shortest hl
  · intro i
    have h := List.count_le_length (a := i) (l := l)
    rw [hl i] at h
    omega

private def schauderBondCount (γ : List (Bond n)) (i : Fin 4) (b : Bool) : ℕ :=
  γ.countP fun a => (a.dir == i) && (a.pos == b)

private def schauderDisplacement (γ : List (Bond n)) : Zp :=
  fun i => (schauderBondCount γ i true : ℤ) - schauderBondCount γ i false

omit [NeZero n] in
private theorem schauder_count_dirs (γ : List (Bond n)) (i : Fin 4) :
    schauderBondCount γ i true + schauderBondCount γ i false = (γ.map Bond.dir).count i := by
  induction γ with
  | nil => rfl
  | cons a γ ih =>
    rcases a with ⟨x, j, b⟩
    cases b <;> by_cases h : j = i <;>
      simp [schauderBondCount, h] at ih ⊢ <;> omega

omit [NeZero n] in
private theorem schauder_displacement_cons (b : Bond n) (γ : List (Bond n)) :
    schauderDisplacement (b :: γ) = schauderStepSign b.pos • e4 b.dir + schauderDisplacement γ := by
  funext i
  rcases b with ⟨x, j, b⟩
  cases b <;> by_cases h : j = i <;>
    simp [schauderDisplacement, schauderBondCount, schauderStepSign, e4,
      h, eq_comm (a := i) (b := j)] <;> omega

private theorem schauder_displacement_bound (γ : List (Bond n)) (i : Fin 4) :
    (schauderDisplacement γ i).natAbs ≤ (γ.map Bond.dir).count i := by
  rw [← schauder_count_dirs]
  exact Int.natAbs_sub_le _ _

private theorem schauder_displacement_end (z : Zp) (γ : List (Bond n))
    (hp : IsPath (SFBox.castS z) γ) :
    SFBox.castS (z + schauderDisplacement γ) = pend (SFBox.castS z) γ := by
  induction γ generalizing z with
  | nil =>
    have e : schauderDisplacement ([] : List (Bond n)) = 0 := by
      funext i
      simp [schauderDisplacement, schauderBondCount]
    rw [e, add_zero, pend]
  | cons b γ ih =>
    obtain ⟨hb, htail⟩ := hp
    have he := schauder_cast_step (n := n) z b.dir b.pos
    have he' : SFBox.castS (z + schauderStepSign b.pos • e4 b.dir) = b.plus := by
      rw [he, ← hb]
    rw [schauder_displacement_cons, ← add_assoc]
    exact (ih _ (he'.symm ▸ htail)).trans (by rw [he']; rfl)

private theorem schauder_path_sign (γ : List (Bond n))
    (hCount : ∀ i, (schauderDisplacement γ i).natAbs = (γ.map Bond.dir).count i)
    (b : Bond n) (hb : b ∈ γ) :
    Int.sign (schauderDisplacement γ b.dir) = schauderStepSign b.pos := by
  have h := hCount b.dir
  rw [← schauder_count_dirs] at h
  change ((schauderBondCount γ b.dir true : ℤ) -
    (schauderBondCount γ b.dir false : ℤ)).natAbs = _ at h
  have hPos : 0 < schauderBondCount γ b.dir b.pos := by
    exact List.countP_pos_iff.mpr ⟨b, hb, by simp⟩
  cases hd : b.pos
  · simp only [schauderStepSign, Bool.false_eq_true, ite_false]
    apply Int.sign_eq_neg_one_of_neg
    simp only [hd] at hPos
    change (schauderBondCount γ b.dir true : ℤ) - schauderBondCount γ b.dir false < 0
    omega
  · simp only [schauderStepSign, ite_true]
    apply Int.sign_eq_one_of_pos
    simp only [hd] at hPos
    change 0 < (schauderBondCount γ b.dir true : ℤ) - schauderBondCount γ b.dir false
    omega

private theorem schauder_project_eq_path (s z : Zp) (γ : List (Bond n))
    (hp : IsPath (SFBox.castS z) γ)
    (hs : ∀ b ∈ γ, s b.dir = schauderStepSign b.pos) :
    schauderProjectPath s z (γ.map Bond.dir) = γ := by
  induction γ generalizing z with
  | nil => rfl
  | cons b γ ih =>
    obtain ⟨he, hp⟩ := hp
    have hsign := hs b (List.mem_cons_self ..)
    have hCast : SFBox.castS (z + s b.dir • e4 b.dir) = b.plus := by
      rw [hsign, schauder_cast_step, ← he]
    have hdec : decide (0 ≤ s b.dir) = b.pos := by
      rw [hsign]
      cases b.pos <;> decide
    have hTail := ih (z + s b.dir • e4 b.dir) (hCast.symm ▸ hp)
      (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, schauderProjectPath, hdec, hTail, ← he]

/-- Every torus shortest path of the tested length is the projection of
an integer shortest path starting at a chosen lift. -/
theorem schauder_lift_shortest {x x' : Site n} {γ : List (Bond n)}
    (hp : IsShortest x x' γ) {z : Zp} (hz : SFBox.castS z = x)
    (hRoom : 2 * γ.length < n) :
    ∃ z' : Zp, SFBox.castS z' = x' ∧
      (∀ i, (z' i - z i).natAbs ≤ γ.length) ∧
      InteriorSchauder.IsShortest z z' (γ.map Bond.dir) ∧
      schauderProjectPath (InteriorSchauder.sgnv z z') z (γ.map Bond.dir) = γ := by
  let z' := z + schauderDisplacement γ
  have hp' : IsPath (SFBox.castS z) γ := hz.symm ▸ hp.1
  have he : SFBox.castS z' = x' :=
    (schauder_displacement_end z γ hp').trans (hz.symm ▸ hp.2.1)
  have hd (i : Fin 4) : z' i - z i = schauderDisplacement γ i := by
    dsimp only [z', Pi.add_apply]
    abel
  have hComp (i : Fin 4) : (z' i - z i).natAbs ≤ γ.length := by
    rw [hd]
    exact (schauder_displacement_bound γ i).trans (by
      simpa only [List.length_map] using List.count_le_length (a := i) (l := γ.map Bond.dir))
  have hD1 : Blocks.d1 x x' = ∑ i, (z' i - z i).natAbs := by
    rw [← hz, ← he]
    exact schauder_d1_cast z z' (fun i => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hComp i)) hRoom)
  have hSum :
      (∑ i, (γ.map Bond.dir).count i) = γ.length := by
    have h := Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (γ.map Bond.dir : Multiset (Fin 4))) (fun a _ => Finset.mem_univ a)
    simpa only [Multiset.coe_count, Multiset.coe_card, List.length_map] using h
  have hLe : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (z' i - z i).natAbs ≤ (γ.map Bond.dir).count i := fun i _ => by
    rw [hd]
    exact schauder_displacement_bound γ i
  have hEq : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (z' i - z i).natAbs = (γ.map Bond.dir).count i :=
    (Finset.sum_eq_sum_iff_of_le hLe).mp (hD1.symm.trans (hp.2.2.symm.trans hSum.symm))
  refine ⟨z', he, hComp, fun i => (hEq i (Finset.mem_univ i)).symm, ?_⟩
  refine schauder_project_eq_path _ _ _ hp' fun b hb => ?_
  rw [InteriorSchauder.sgnv, hd]
  exact schauder_path_sign γ (fun i => by rw [← hd]; exact hEq i (Finset.mem_univ i)) b hb

/-- A short torus path in a chart has the prescribed centered lifts of
both endpoints. -/
theorem schauder_lift_shortest_in_cube {x x' y : Site n} {γ : List (Bond n)} {R M : ℕ}
    (hx : Blocks.dinf x y ≤ R) (hLen : Blocks.d1 x x' ≤ M) (hRoom : 2 * (R + M) < n)
    (hp : IsShortest x x' γ) :
    let z := liftZ (SFBox.xbar y) x
    let z' := liftZ (SFBox.xbar y) x'
    InteriorSchauder.IsShortest z z' (γ.map Bond.dir) ∧
      schauderProjectPath (InteriorSchauder.sgnv z z') z (γ.map Bond.dir) = γ := by
  intro z z'
  have hLen' := hp.2.2.trans_le hLen
  have hCast : SFBox.castS z = x := schauder_cast_lift y x
  obtain ⟨w, hEnd, hDiff, hInt, hProj⟩ := schauder_lift_shortest hp hCast (by omega)
  have hZ : InteriorSchauder.InQ (SFBox.xbar y) (2 * (R : ℤ)) z := schauder_lift_in_cube hx
  have hW : InteriorSchauder.InQ (SFBox.xbar y) (2 * ((R + M : ℕ) : ℤ)) w := by
    intro i
    have hi : ((w i - z i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast (hDiff i).trans hLen'
    rw [Int.natCast_natAbs] at hi
    have ht := abs_add_le (w i - z i) (z i - SFBox.xbar y i)
    rw [show (w i - z i) + (z i - SFBox.xbar y i) = w i - SFBox.xbar y i by ring] at ht
    have hz := hZ i
    push_cast
    omega
  have e : z' = w := by
    dsimp only [z']
    rw [← hEnd]
    exact schauder_lift_cast hW hRoom
  exact ⟨e.symm ▸ hInt, e.symm ▸ hProj⟩

end Paths

section Stencil

variable {n N : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Field" => Form1 N n
local notation "Scalars" => Form0 N n

/-- The local exponent fields pulled back from the torus. -/
def schauderLiftField (A : Field) : Fin 4 → Zp → Mat := fun μ z => A μ (SFBox.castS z)

/-- One positive covariant difference in the integer chart. -/
theorem schauder_lift_Dfw (η : ℝ) (A : Field) (V : Config N n) (f : Scalars) (μ : Fin 4) (z : Zp)
    (hBond : V μ (SFBox.castS z) = expU (Complex.I • ((η : ℂ) • A μ (SFBox.castS z)))) :
    InteriorSchauder.Dfw η (schauderLiftField A) μ (f ∘ SFBox.castS) z =
      Dfw (η : ℂ) V μ f (SFBox.castS z) := by
  rw [InteriorSchauder.Dfw, Dfw, InteriorSchauder.Uf, ← Complex.ofReal_inv, hBond]
  simp only [Function.comp_apply, SFBox.castS_add_e4, schauderLiftField]
  rfl

/-- One negative covariant difference in the integer chart. -/
theorem schauder_lift_Dbw (η : ℝ) (A : Field) (V : Config N n) (f : Scalars) (μ : Fin 4) (z : Zp)
    (hBond : V μ (SFBox.castS (z - e4 μ)) =
      expU (Complex.I • ((η : ℂ) • A μ (SFBox.castS (z - e4 μ))))) :
    InteriorSchauder.Dbw η (schauderLiftField A) μ (f ∘ SFBox.castS) z =
      Dbw (η : ℂ) V μ f (SFBox.castS z) := by
  rw [InteriorSchauder.Dbw, Dbw, InteriorSchauder.Ub, ← Complex.ofReal_inv]
  simp only [Config.val, Bool.false_eq_true, ite_false]
  rw [← SFBox.castS_sub_e4, hBond, expU_inv, smul_neg]
  simp only [Function.comp_apply, schauderLiftField]
  rfl

/-- The two bonds in each coordinate suffice to transfer the Laplacian. -/
theorem schauder_lift_Lap (η : ℝ) (A : Field) (V : Config N n) (f : Scalars) (z : Zp)
    (hPos : ∀ μ, V μ (SFBox.castS z) = expU (Complex.I • ((η : ℂ) • A μ (SFBox.castS z))))
    (hNeg : ∀ μ, V μ (SFBox.castS (z - e4 μ)) =
      expU (Complex.I • ((η : ℂ) • A μ (SFBox.castS (z - e4 μ))))) :
    InteriorSchauder.covLap η (schauderLiftField A) (f ∘ SFBox.castS) z =
      Lap (η : ℂ) V f (SFBox.castS z) := by
  change (∑ μ, InteriorSchauder.Dbw η (schauderLiftField A) μ
    (InteriorSchauder.Dfw η (schauderLiftField A) μ (f ∘ SFBox.castS)) z) =
    ∑ μ, Dbw (η : ℂ) V μ (Dfw (η : ℂ) V μ f) (SFBox.castS z)
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hf := schauder_lift_Dfw η A V f μ z (hPos μ)
  have hb := schauder_lift_Dfw η A V f μ (z - e4 μ) (hNeg μ)
  have h := schauder_lift_Dbw η A V (Dfw (η : ℂ) V μ f) μ z (hNeg μ)
  rw [← h, InteriorSchauder.Dbw, InteriorSchauder.Dbw, hf, hb]
  rfl

/-- The covariant transport in the chart equals the torus transport along
the projected path when each of its edges stays in the chart. -/
theorem schauder_project_path_hol (η : ℝ) (A : Field) (V : Config N n)
    (Q : Zp → Prop) (s : Zp)
    (hV : ∀ i z, Q z → Q (z + e4 i) →
      V i (SFBox.castS z) = InteriorSchauder.Uf η (schauderLiftField A) i z)
    (z : Zp) (l : List (Fin 4))
    (hp : InteriorSchauder.WalkIn s
      (fun z i => Q z ∧ Q (z + s i • e4 i) ∧ (s i = 1 ∨ s i = -1)) z l) :
    V.hol (schauderProjectPath s z l) =
      InteriorSchauder.pathT η (schauderLiftField A) s z l := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨⟨hz, hz', hs⟩, ht⟩ := hp
    have hh := ih _ ht
    simp only [Config.hol] at hh
    simp only [schauderProjectPath, Config.hol, List.map_cons, List.prod_cons,
      InteriorSchauder.pathT, hh]
    congr 1
    rcases hs with hs | hs
    · have hEnd : Q (z + e4 i) := by simpa only [hs, one_smul] using hz'
      simpa only [hs, zero_le_one, decide_true, ite_true, Config.val,
        InteriorSchauder.bondT] using hV i z hz hEnd
    · have hStart : Q (z - e4 i) := by
        simpa only [hs, neg_smul, one_smul, ← sub_eq_add_neg] using hz'
      have hEnd : Q (z - e4 i + e4 i) := by rwa [sub_add_cancel]
      have h := hV i (z - e4 i) hStart hEnd
      have hNot : ¬ (0 : ℤ) ≤ -1 := by decide
      have hDec : decide ((0 : ℤ) ≤ -1) = false := by decide
      simp only [InteriorSchauder.bondT, hs, ite_eq_right hNot, hDec, Config.val,
        Bool.false_eq_true, ite_false, ← SFBox.castS_sub_e4, h, expU_inv,
        InteriorSchauder.Uf, InteriorSchauder.Ub, smul_neg]

theorem schauder_project_shortest_hol (η : ℝ) (A : Field) (V : Config N n)
    {c z z' : Zp} {R : ℤ} {l : List (Fin 4)}
    (hp : InteriorSchauder.IsShortest z z' l)
    (hz : InteriorSchauder.InQ c R z) (hz' : InteriorSchauder.InQ c R z')
    (hV : ∀ i x, InteriorSchauder.InQ c R x → InteriorSchauder.InQ c R (x + e4 i) →
      V i (SFBox.castS x) = InteriorSchauder.Uf η (schauderLiftField A) i x) :
    V.hol (schauderProjectPath (InteriorSchauder.sgnv z z') z l) =
      InteriorSchauder.pathT η (schauderLiftField A) (InteriorSchauder.sgnv z z') z l := by
  apply schauder_project_path_hol η A V _ _ hV
  refine InteriorSchauder.WalkIn.mono (fun x i h => ⟨h.1, h.2.1, ?_⟩) l z
    (InteriorSchauder.walk_inQ hp hz hz')
  rcases InteriorSchauder.sgnv_cases z z' i with h₁ | h₂ | h₀
  · exact Or.inl h₁
  · exact Or.inr h₂
  · exact (h.2.2 h₀).elim

end Stencil

end

end CoreLean.WalkLocal
