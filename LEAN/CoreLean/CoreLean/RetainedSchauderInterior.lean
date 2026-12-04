import CoreLean.RetainedSchauder
import CoreLean.RetainedSchauderLift

/-! The interior Schauder estimate transferred to a cube of the fine torus. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SequenceAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Zp" => (Fin 4 → ℤ)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "Q[" y "," r "]" => InteriorSchauder.InQ (SFBox.xbar (y : Bp S).1) r

/-- The manuscript's torus circumference provides room for the centered chart. -/
theorem schauder_torus_width (hT : 16 ≤ ellT S.L S.mT) (y : Bp S) :
    16 * K[y] ≤ SequenceAverages.N0 S := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hTop : spacing[y] ≤ 1 := by
    have h := pow_le_pow_right₀ hL (S.toDomSeq.sc_le y.1)
    calc
      _ ≤ a0 S * (S.L : ℝ) ^ S.k := mul_le_mul_of_nonneg_left h (a0_pos S).le
      _ = _ := inv_mul_cancel₀ (pow_pos (lt_of_lt_of_le zero_lt_one hL) _).ne'
  rw [ellT_eq_N S.Lpos (N0_eq S)] at hT
  have h : (16 * (K[y] : ℝ)) * a0 S ≤ (SequenceAverages.N0 S : ℝ) * a0 S := by
    calc
      _ = 16 * spacing[y] := by unfold aB; push_cast; ring
      _ ≤ 16 := by linarith
      _ ≤ _ := hT
  exact_mod_cast (le_of_mul_le_mul_right h (a0_pos S))

/-- The integer cube of the interior estimate projects into the physical cube. -/
theorem schauder_cast_in_inner_cube {y : Bp S} {z : Zp}
    (hz : Q[y, 8 * (K[y] : ℤ)] z) : SFBox.castS z ∈ schauderCube y 4 := by
  have e : 2 * ((4 * K[y] : ℕ) : ℤ) = 8 * (K[y] : ℤ) := by push_cast; ring
  exact schauder_cast_in_cube y.1 (R := 4 * K[y]) (e.symm ▸ hz)

private theorem schauder_lift_in_test_cube {y : Bp S} {x : Fine}
    (hx : Blocks.dinf x y.1 ≤ 2 * K[y] - 1) :
    Q[y, 4 * (K[y] : ℤ) - 2] (liftZ (SFBox.xbar y.1) x) := by
  have hK : 0 < K[y] := pow_pos S.Lpos _
  have h := schauder_lift_in_cube hx
  rw [Nat.cast_sub (show 1 ≤ 2 * K[y] by omega)] at h
  convert h using 1 <;> push_cast <;> ring

private theorem schauder_lift_dfw (A : Forms) (μ ν : Fin 4) (z : Zp) :
    dfw (a0 S) ν (schauderLiftField A μ) z =
      Dfw (a0 S : ℂ) RelativeAverage.oneC ν (A μ) (SFBox.castS z) := by
  simp only [dfw, schauderLiftField, Dfw, RelativeAverage.oneC, Ad_one,
    SFBox.castS_add_e4, ← Complex.ofReal_inv]
  rfl

/-- The points where the localized interior equation is needed. -/
def schauderEquationCube (y : Bp S) : Set Fine :=
  {x | 2 * Blocks.dinf x y.1 ≤ 5 * K[y]}

private theorem schauder_cast_in_equation_cube {y : Bp S} {z : Zp}
    (hz : Q[y, 5 * (K[y] : ℤ)] z) : SFBox.castS z ∈ schauderEquationCube y := by
  have hz' : Q[y, 2 * ((5 * K[y] / 2 : ℕ) : ℤ)] z := by
    intro i
    have hi : 2 * (z i - SFBox.xbar y.1 i).natAbs ≤ 5 * K[y] := by
      have h : (2 : ℤ) * ((z i - SFBox.xbar y.1 i).natAbs : ℤ) ≤ 5 * (K[y] : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hz i
      exact_mod_cast h
    have hi' : (z i - SFBox.xbar y.1 i).natAbs ≤ 5 * K[y] / 2 := by omega
    have hi'' : ((z i - SFBox.xbar y.1 i).natAbs : ℤ) ≤ ((5 * K[y] / 2 : ℕ) : ℤ) := by
      exact_mod_cast hi'
    rw [Int.natCast_natAbs] at hi''
    exact mul_le_mul_of_nonneg_left hi'' (by norm_num)
  have h := schauder_cast_in_cube y.1 hz'
  change 2 * Blocks.dinf (SFBox.castS z) y.1 ≤ 5 * K[y]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
-- Lift the equation and inputs once, then use the existing scalar interior estimate.
/-- The interior estimate for the actual covariant differences and
shortest paths on the torus, using the equation only on the support of
the localization. -/
theorem retained_schauder_interior_on_torus_of_inner_equation
    (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (y : Bp S) (hTorus : 16 ≤ ellT S.L S.mT)
    {β T q Λ₀ : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hΛ₀ : 0 ≤ Λ₀)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V i x = expU (Complex.I • ((a0 S : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a0 S : ℂ) RelativeAverage.oneC j (A i) x‖ ≤ 1 / 32)
    (v f ρ : Scalars) (μ : Fin 4)
    (heq : ∀ x ∈ schauderEquationCube y,
      Lap (a0 S : ℂ) V v x = Dbw (a0 S : ℂ) V μ f x + ρ x)
    (hv : ∀ x ∈ schauderCube y 4, ‖v x‖ ≤ T * spacing[y])
    (hdv : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      ‖Dfw (a0 S : ℂ) V i v x‖ ≤ T)
    (hρ : ∀ x ∈ schauderEquationCube y, ‖ρ x‖ ≤ q * T / spacing[y])
    (hf : ∀ x ∈ schauderCube y 4, ‖f x‖ ≤ Λ₀)
    (hmod : ∀ (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      x ∈ schauderCube y 4 → x' ∈ schauderCube y 4 → Blocks.d1 x x' ≤ K[y] →
      IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x') - f x‖ ≤ Λ₀ * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β)
    (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : Blocks.dinf x y.1 ≤ 2 * K[y] - 1) (hx' : Blocks.dinf x' y.1 ≤ 2 * K[y] - 1)
    (hd : Blocks.d1 x x' ≤ K[y]) (hγ : IsShortest x x' γ) (ν : Fin 4) :
    ‖Ad (V.hol γ) (Dfw (a0 S : ℂ) V ν v x') - Dfw (a0 S : ℂ) V ν v x‖ ≤
      InteriorSchauder.CI β * ((1 + q) * T + Λ₀) * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := by
  let K := K[y]
  let c := SFBox.xbar y.1
  let η := a0 S
  let A' := schauderLiftField A
  let v' : Zp → Mat := v ∘ SFBox.castS
  let f' : Zp → Mat := f ∘ SFBox.castS
  let ρ' (z : Zp) : Mat :=
    if 2 * Blocks.dinf (SFBox.castS z) y.1 ≤ 5 * K then ρ (SFBox.castS z) else 0
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hη : 0 < η := a0_pos S
  have ha : (K : ℝ) * η = spacing[y] := by dsimp only [K, η, aB]; push_cast; ring
  have hWidth : 16 * K ≤ SequenceAverages.N0 S := schauder_torus_width hTorus y
  have hCastAdd (z : Zp) (i : Fin 4) :
      SFBox.castS (n := SequenceAverages.N0 S) (z + e4 i) = SFBox.castS z + unit _ i :=
    SFBox.castS_add_e4 z i
  have hBond (i) (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z)
      (hz' : InteriorSchauder.InQ c (8 * K) (z + e4 i)) :
      V i (SFBox.castS z) = InteriorSchauder.Uf η A' i z := by
    exact (hA i (SFBox.castS z) (schauder_cast_in_inner_cube hz)
      (hCastAdd z i ▸ schauder_cast_in_inner_cube hz')).2
  have hA' (i) (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z)
      (hz' : InteriorSchauder.InQ c (8 * K) (z + e4 i)) :
      (K * η) * ‖A' i z‖ ≤ 1 / 32 := by
    rw [ha]
    exact (hA i (SFBox.castS z) (schauder_cast_in_inner_cube hz)
      (hCastAdd z i ▸ schauder_cast_in_inner_cube hz')).1
  have hdA' (i j) (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z)
      (hzj : InteriorSchauder.InQ c (8 * K) (z + e4 j))
      (hzi : InteriorSchauder.InQ c (8 * K) (z + e4 i))
      (hzji : InteriorSchauder.InQ c (8 * K) (z + e4 j + e4 i)) :
      (K * η) ^ 2 * ‖dfw η j (A' i) z‖ ≤ 1 / 32 := by
    rw [ha, schauder_lift_dfw]
    exact hdA i j _ (schauder_cast_in_inner_cube hz)
      (hCastAdd z i ▸ schauder_cast_in_inner_cube hzi)
      (hCastAdd z j ▸ schauder_cast_in_inner_cube hzj)
      (by simpa only [hCastAdd] using schauder_cast_in_inner_cube hzji)
  have heq' (z : Zp) (hz : InteriorSchauder.InQ c (5 * K) z) :
      InteriorSchauder.covLap η A' v' z = InteriorSchauder.Dbw η A' μ f' z + ρ' z := by
    have hz₀ := hz.mono (by omega : (5 : ℤ) * K ≤ 8 * K)
    have hb (i : Fin 4) : V i (SFBox.castS (z - e4 i)) =
        InteriorSchauder.Uf η A' i (z - e4 i) := by
      apply hBond i (z - e4 i) ((hz.sub_e i).mono (by omega))
      rwa [sub_add_cancel]
    rw [schauder_lift_Lap η A V v z (fun i => hBond i z hz₀ ((hz.add_e i).mono (by omega))) hb,
      schauder_lift_Dbw η A V f μ z (hb μ)]
    have h := schauder_cast_in_equation_cube hz
    simpa only [ρ', ite_eq_left (show 2 * Blocks.dinf (SFBox.castS z) y.1 ≤ 5 * K from h)] using
      heq _ h
  have hmod' (z z' : Zp) (l : List (Fin 4)) (hz : InteriorSchauder.InQ c (8 * K) z)
      (hz' : InteriorSchauder.InQ c (8 * K) z') (hd : l1 (z' - z) ≤ K)
      (hp : InteriorSchauder.IsShortest z z' l) :
      ‖Ad (InteriorSchauder.pathT η A' (InteriorSchauder.sgnv z z') z l) (f' z') - f' z‖ ≤
        Λ₀ * (η * l1 (z' - z) / (K * η)) ^ β := by
    let path := schauderProjectPath (n := SequenceAverages.N0 S) (InteriorSchauder.sgnv z z') z l
    have hlen : l.length ≤ K := by exact_mod_cast ((InteriorSchauder.length_eq_l1 hp).trans_le hd)
    have hPath : IsShortest (SFBox.castS z) (SFBox.castS z') path :=
      schauder_project_shortest hp (by omega)
    have hDist : Blocks.d1 (SFBox.castS (n := SequenceAverages.N0 S) z) (SFBox.castS z') =
        l.length := by
      simpa only [path, schauder_project_path_length] using hPath.2.2.symm
    have hv := hmod _ _ path (schauder_cast_in_inner_cube hz) (schauder_cast_in_inner_cube hz')
      (hDist.trans_le hlen) hPath
    rw [schauder_project_shortest_hol η A V hp hz hz' hBond, hDist,
      InteriorSchauder.length_eq_l1 hp] at hv
    have hKa : (K : ℝ) = aB S y := by dsimp only [K, aB]; push_cast; rfl
    have e : η * l1 (z' - z) / (K * η) = l1 (z' - z) / aB S y := by
      rw [hKa]
      field_simp [hη.ne', (aB_pos S y).ne']
    rw [e]
    exact hv
  let z := liftZ c x
  let z' := liftZ c x'
  have hzT : SFBox.castS z = x := schauder_cast_lift y.1 x
  have hz'T : SFBox.castS z' = x' := schauder_cast_lift y.1 x'
  have hz : InteriorSchauder.InQ c (4 * K - 2) z := schauder_lift_in_test_cube hx
  have hz' : InteriorSchauder.InQ c (4 * K - 2) z' := schauder_lift_in_test_cube hx'
  obtain ⟨hInt, hProj⟩ := schauder_lift_shortest_in_cube hx hd (by omega) hγ
  have hℓ : l1 (z' - z) = (Blocks.d1 x x' : ℝ) := by
    rw [← InteriorSchauder.length_eq_l1 hInt, List.length_map, hγ.2.2]
  have hv' (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z) : ‖v' z‖ ≤ T * (K * η) := by
    rw [ha]
    exact hv _ (schauder_cast_in_inner_cube hz)
  have hdv' (i) (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z)
      (hz' : InteriorSchauder.InQ c (8 * K) (z + e4 i)) :
      ‖InteriorSchauder.Dfw η A' i v' z‖ ≤ T := by
    rw [schauder_lift_Dfw η A V v i z (hBond i z hz hz')]
    exact hdv i _ (schauder_cast_in_inner_cube hz)
      (hCastAdd z i ▸ schauder_cast_in_inner_cube hz')
  have hρ' (z : Zp) (hz : InteriorSchauder.InQ c (8 * K) z) : ‖ρ' z‖ ≤ q * T / (K * η) := by
    rw [ha]
    by_cases h : 2 * Blocks.dinf (SFBox.castS z) y.1 ≤ 5 * K
    · simpa only [ρ', ite_eq_left h] using hρ (SFBox.castS z) h
    · simp only [ρ', ite_eq_right h, norm_zero]
      exact div_nonneg (mul_nonneg hq hT) (mul_nonneg hη.le (aB_pos S y).le)
  have hh := InteriorSchauder.schauder_step hβ hβ₁ hη hK hA' hdA' heq'
    hT hq hΛ₀ hv' hdv' hρ' (fun z hz => hf _ (schauder_cast_in_inner_cube hz))
    hmod' (fun _ => 1) (Z₀ := 1) (Zβ := 0) (by simp) (by simp)
    hz hz' (by rw [hℓ]; exact_mod_cast hd) hInt ν
  have hz₀ := hz.mono (by omega : (4 : ℤ) * K - 2 ≤ 8 * K)
  have hz'₀ := hz'.mono (by omega : (4 : ℤ) * K - 2 ≤ 8 * K)
  rw [← schauder_project_shortest_hol η A V hInt hz₀ hz'₀ hBond, hProj] at hh
  simp only [Complex.ofReal_one, one_smul, zero_mul, add_zero, one_mul] at hh
  rw [schauder_lift_Dfw η A V v ν z (hBond ν z hz₀ ((hz.add_e ν).mono (by omega))),
    schauder_lift_Dfw η A V v ν z' (hBond ν z' hz'₀ ((hz'.add_e ν).mono (by omega))),
    hzT, hz'T, hℓ] at hh
  simpa only [K, aB, Nat.cast_pow] using hh

/-- The torus interior estimate with the equation and remainder bound
given on the full chart cube. -/
theorem retained_schauder_interior_on_torus
    (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (y : Bp S) (hTorus : 16 ≤ ellT S.L S.mT)
    {β T q Λ₀ : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hΛ₀ : 0 ≤ Λ₀)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V i x = expU (Complex.I • ((a0 S : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a0 S : ℂ) RelativeAverage.oneC j (A i) x‖ ≤ 1 / 32)
    (v f ρ : Scalars) (μ : Fin 4)
    (heq : ∀ x ∈ schauderCube y 4,
      Lap (a0 S : ℂ) V v x = Dbw (a0 S : ℂ) V μ f x + ρ x)
    (hv : ∀ x ∈ schauderCube y 4, ‖v x‖ ≤ T * spacing[y])
    (hdv : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      ‖Dfw (a0 S : ℂ) V i v x‖ ≤ T)
    (hρ : ∀ x ∈ schauderCube y 4, ‖ρ x‖ ≤ q * T / spacing[y])
    (hf : ∀ x ∈ schauderCube y 4, ‖f x‖ ≤ Λ₀)
    (hmod : ∀ (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      x ∈ schauderCube y 4 → x' ∈ schauderCube y 4 → Blocks.d1 x x' ≤ K[y] →
      IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x') - f x‖ ≤ Λ₀ * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β)
    (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : Blocks.dinf x y.1 ≤ 2 * K[y] - 1) (hx' : Blocks.dinf x' y.1 ≤ 2 * K[y] - 1)
    (hd : Blocks.d1 x x' ≤ K[y]) (hγ : IsShortest x x' γ) (ν : Fin 4) :
    ‖Ad (V.hol γ) (Dfw (a0 S : ℂ) V ν v x') - Dfw (a0 S : ℂ) V ν v x‖ ≤
      InteriorSchauder.CI β * ((1 + q) * T + Λ₀) * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := by
  have hSub : schauderEquationCube y ⊆ schauderCube y 4 := by
    intro z hz
    change 2 * Blocks.dinf z y.1 ≤ 5 * K[y] at hz
    change Blocks.dinf z y.1 ≤ 4 * K[y]
    omega
  exact retained_schauder_interior_on_torus_of_inner_equation V A y hTorus hβ hβ₁ hT hq hΛ₀
    hA hdA v f ρ μ (fun z hz => heq z (hSub hz)) hv hdv (fun z hz => hρ z (hSub hz))
    hf hmod x x' γ hx hx' hd hγ ν

end

end CoreLean.WalkLocal
