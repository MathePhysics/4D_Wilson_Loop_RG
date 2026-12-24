module

public import CoreLean.RetainedAdmissibleTransformation
public import CoreLean.RetainedBlockAverageTransports

@[expose] public section

/-! Coordinates of the sites of a determining block in the relative-average chart. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths AxialReference AxialStraightLattice RegularAverages
  BoxGeometry RelativeAverage RetainedInteriorParentChain

noncomputable section

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- Each site in a determining block has a centred relative-average chart
coordinate. The chart also contains its outgoing bond in direction zero. -/
theorem determiningBlock_img (S : SeqDom) (p : BPt S) (c : Fin 4 → ℤ)
    (hCentre : LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1 =
      crd S p.val.1 p.val.2) :
    ∀ l ≤ p.val.1, ∀ y : Level[S,l], levelPoint S l y ∈ S.Δy p.val →
      ∃ z : Fin 4 → ℤ, RB (hS S) p.val.1 0 l z 0 ∧
        (∀ i, -Hw (hS S) p.val.1 l ≤ z i ∧ z i ≤ Hw (hS S) p.val.1 l) ∧
        y = img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 l) l z := by
  let n := p.val.1
  let h := hS S
  let b := LevelsBridge.baseOf h S.mT S.k c n
  let P := fun l => ∀ y : Level[S,l], levelPoint S l y ∈ S.Δy p.val →
    ∃ z : Fin 4 → ℤ, Lat (Lz h) l z ∧ (∀ i, -Hw h n l ≤ z i ∧ z i ≤ Hw h n l) ∧
      y = img h (b l) l z
  have hP (l : ℕ) (hl : l ≤ n) : P l := by
    refine Nat.decreasingInduction' (motive := P) ?_ hl ?_
    · intro j hj _ ih y hy
      have hjk := hj.trans_le p.property.1
      let w := parent S j y
      let d := offP h (parentCoordinate S j y)
      obtain ⟨z, hz, hzB, hzw⟩ := ih w (parent_mem_determining_block S p hj y hy)
      refine ⟨z + Lz h ^ j • d, lat_add_smul (CoreLean.AxialStraightLattice.lat_le hz) d, ?_, ?_⟩
      · intro i
        have hdz := offP_inM h (parentCoordinate S j y) i
        change -(h : ℤ) ≤ d i ∧ d i ≤ h at hdz
        have hp := (pow_pos (Lz_pos h) j).le
        have hLo := mul_le_mul_of_nonneg_left hdz.1 hp
        have hHi := mul_le_mul_of_nonneg_left hdz.2 hp
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hw_step (l := j)]
        constructor <;> nlinarith only [hLo, hHi, (hzB i).1, (hzB i).2]
      · rw [← img_add (b j) (CoreLean.AxialStraightLattice.lat_le hz)]
        have hUp : embedSite[S] j w = img h (b j) j z := by
          rw [hzw]
          exact LevelsBridge.up_img h S.mT S.k b j hjk
            (LevelsBridge.base_up h S.mT S.k c n j hj hjk) z hz
        rw [← hUp]
        exact parentCoordinate_eq_ofs S hjk y
    · intro y hy
      refine ⟨0, (fun i => by simp), (fun i => by simp [Hw_self]), ?_⟩
      rw [at_top_eq_centre S p y hy]
      change crd S n p.val.2 = img h (b n) n 0
      rw [img, show qt h n 0 = 0 by funext i; simp [qt], ofs_zero]
      exact hCentre.symm
  intro l hl y hy
  obtain ⟨z, hz, hBox, he⟩ := hP l hl y hy
  refine ⟨z, ⟨hz, ?_, ?_⟩, hBox, he⟩
  · intro i
    have hp := (pow_pos (Lz_pos h) n).le
    have hi := hBox i
    change -Hw h n l ≤ z i ∧ z i ≤ (if i = 0 ∨ i = 0 then Lz h ^ n else 0) + Hw h n l
    split_ifs <;> omega
  · change Rg h n 0 l (z + Lz h ^ l • Pi.single 0 1)
    intro i
    have hp := (pow_pos (Lz_pos h) l).le
    have hpn : Lz h ^ l ≤ Lz h ^ n := pow_le_pow_right₀ (Lz_one h) hl
    have hi := hBox i
    by_cases hi₀ : i = 0
    · subst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        true_or, ite_true]
      omega
    · simpa only [RegularAverages.InR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi₀,
        mul_zero, add_zero, hi₀, or_self, ite_false, zero_add] using hi

/-- The fine points of the retained average block are exactly the points
in the physical determining block. -/
theorem determiningBlock_fine_iff_retainedAverageBlock (S : SeqDom) (p : BPt S) (c : Fin 4 → ℤ)
    (hCentre : LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1 =
      crd S p.val.1 p.val.2) (y : Level[S,0]) :
    S.ef y ∈ S.Δy p.val ↔ y ∈ retainedAverageBlock (hS S) S.mT S.k p.val.1 c := by
  let h := hS S
  let n := p.val.1
  let b := LevelsBridge.baseOf h S.mT S.k c n
  constructor
  · intro hy
    obtain ⟨z, _, hBox, he⟩ := determiningBlock_img S p c hCentre 0 (Nat.zero_le _) y hy
    refine ⟨z, hBox, ?_⟩
    exact he.trans (congrArg (ofs (b 0)) (funext fun i => by simp [qt]))
  · rintro ⟨z, hz, rfl⟩
    change levelPoint S 0 (ofs (b 0) z) ∈ S.Δy p.val
    have hBase (l : ℕ) (hl : l ≤ n) : levelPoint S l (b l) = p.val.2 := by
      refine Nat.decreasingInduction' (motive := fun j => levelPoint S j (b j) = p.val.2) ?_ hl ?_
      · intro j hj _ ih
        have hjk := hj.trans_le p.property.1
        have he : embedSite[S] j (b (j + 1)) = b j := LevelsBridge.base_up h S.mT S.k c n j hj hjk
        calc
          levelPoint S j (b j) = levelPoint S j (embedSite[S] j (b (j + 1))) :=
            congrArg (levelPoint S j) he.symm
          _ = levelPoint S (j + 1) (b (j + 1)) := levelPoint_up S hjk _
          _ = p.val.2 := ih
      · change levelPoint S n (LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1) = p.val.2
        rw [hCentre]
        exact levelPoint_crd S p.property.1 p.property.2.1.2
    refine S.mem_Δy.mpr ⟨?_, levelPoint_mem_lattice S (Nat.zero_le _) _⟩
    rw [levelPoint_ofs S (Nat.zero_le _) (b 0) z, hBase 0 (Nat.zero_le _), Lattices.Δ, mem_cell]
    simp only [add_sub_cancel_left]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (Lattices.sp_pos S.Lpos n).le (by norm_num))).2
    intro i
    have hL : Lz h = (S.L : ℤ) := by
      change (2 * (hS S : ℤ) + 1 : ℤ) = (S.L : ℤ)
      exact_mod_cast (L_eq S).symm
    have hTwo := two_Hw h n 0
    have hHw : 2 * (Hw h n 0 : ℝ) = (S.L : ℝ) ^ n - 1 := by
      rw [hL, pow_zero] at hTwo
      exact_mod_cast hTwo
    have hAbs : |(z i : ℝ)| ≤ (Hw h n 0 : ℝ) := by
      have hi := hz i
      exact abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    calc
      _ ≤ |(z i : ℝ) * sp S.L S.k 0| := norm_coe_le _
      _ = |(z i : ℝ)| * sp S.L S.k 0 := by
        rw [abs_mul, abs_of_pos (Lattices.sp_pos S.Lpos 0)]
      _ ≤ (Hw h n 0 : ℝ) * sp S.L S.k 0 :=
        mul_le_mul_of_nonneg_right hAbs (Lattices.sp_pos S.Lpos 0).le
      _ ≤ sp S.L S.k n / 2 := by
        have h := mul_le_mul_of_nonneg_right
          (show (Hw h n 0 : ℝ) ≤ (S.L : ℝ) ^ n / 2 by linarith) (Lattices.sp_pos (k := S.k) S.Lpos 0).le
        simpa only [sp, pow_zero, one_mul, div_mul_eq_mul_div] using h

end

end CoreLean.RetainedGauge
