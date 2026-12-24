module

public import CoreLean.RetainedAdmissibleBlockChart
public import CoreLean.AxialRegular

@[expose] public section

/-! Bond coordinates in a determining block. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths AxialReference AxialStraightLattice RegularAverages
  BoxGeometry RelativeAverage AxialRegular

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A positive level bond with both ends in a determining block has a
bond coordinate in the relative-average chart of that block. -/
theorem determiningBlock_img_bond (S : SeqDom) (p : BPt S) (c : Fin 4 → ℤ)
    (hCentre : LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1 =
      crd S p.val.1 p.val.2) (l : ℕ) (hl : l ≤ p.val.1)
    (y : Level[S,l]) (μ : Fin 4)
    (hy : levelPoint S l y ∈ S.Δy p.val)
    (hy' : levelPoint S l (y + unit _ μ) ∈ S.Δy p.val) :
    ∃ z : Fin 4 → ℤ, RB (hS S) p.val.1 0 l z μ ∧
      y = img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 l) l z := by
  let h := hS S
  let n := p.val.1
  let b := LevelsBridge.baseOf h S.mT S.k c n l
  obtain ⟨z, hz, hzBox, hZ⟩ := determiningBlock_img S p c hCentre l hl y hy
  obtain ⟨w, hw, hwBox, hW⟩ := determiningBlock_img S p c hCentre l hl (y + unit _ μ) hy'
  let z' := z + Lz h ^ l • Pi.single μ 1
  have hzLat : Lat (Lz h) l z' := lat_add_smul hz.1 _
  have hImg : img h b l z' = img h b l w := by
    rw [← img_unit b hz.1 μ, ← hZ]
    exact hW
  have hTorusN : 3 * (2 * h + 1) ^ (n - l) ≤ nn h S.mT S.k l := by
    have hL : 3 ≤ 2 * h + 1 := by
      rw [← L_eq S]
      exact S.three_le_L
    have hLpos : 0 < 2 * h + 1 := by omega
    have hT := Nat.pow_le_pow_right hLpos S.one_le_mT
    calc
      _ ≤ (2 * (2 * h + 1) ^ S.mT) * (2 * h + 1) ^ (S.k - l) := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hLpos (Nat.sub_le_sub_right p.property.1 l))
        rw [pow_one] at hT
        omega
      _ = _ := by rw [nn, pow_add, mul_assoc]
  have hTorus : 3 * Lz h ^ (n - l) ≤ (nn h S.mT S.k l : ℤ) := by
    have hLz : Lz h = ((2 * h + 1 : ℕ) : ℤ) := by simp [Lz]
    rw [hLz]
    exact_mod_cast hTorusN
  have hCoords : z' = w := by
    apply decode_pt hl hTorus b hzLat hw.1 hImg
    intro i
    have h₀ : -Hw h n l ≤ z i ∧ z i ≤ Hw h n l := hzBox i
    have h₁ : -Hw h n l ≤ w i ∧ w i ≤ Hw h n l := hwBox i
    have hWidth := two_Hw h n l
    have hp : 0 < Lz h ^ n := pow_pos (Lz_pos h) n
    have hp' : 0 < Lz h ^ l := pow_pos (Lz_pos h) l
    change |z' i - w i| < 3 * Lz h ^ n
    rw [abs_lt]
    dsimp only [z']
    by_cases hi : i = μ
    · subst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi, mul_zero, add_zero]
      omega
  refine ⟨z, ⟨hz.1, hz.2.1, ?_⟩, hZ⟩
  change Rg h n 0 l z'
  exact hCoords.symm ▸ hw.2.1

end CoreLean.RetainedGauge
