module

public import CoreLean.RetainedUnitForm

@[expose] public section

/-! # `thm:unit-lattice`(i), step 4 (4e): the energy of the line averages, localised

`eq:circulation-step` iterated in the form of the core's proof: for the line averages `W_{j+1} = TW_j`
(`tstep`), `|(∂W_j)(p')|² ≤ Σ_q w_j(p', q)|(∂W_0)(q)|²` with weights `w_j ≥ 0` whose columns sum to at most `1`
(`Σ_{p'} w_j(p', q) ≤ 1`), the weights not depending on `W`. The recursion is that of `hs2_circ_tstep_le`:
`w_{j+1}(p', q) = L⁻²Σ_{x ∈ B¹(y)}Σ_{a, b < L} w_j(p'_{x,a,b}, q)`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open MultiscaleAverages LatticePaths BlockPaths

variable {N : ℕ}

/-- The plaquettes `(μ, ν, y)` of `T^{(j)}`. -/
abbrev Pl (h m k j : ℕ) := Fin 4 × Fin 4 × Site (nn h m k j)

/-- The sub-plaquettes of `p' = (μ, ν, y)` of `T^{(j+1)}` in `T^{(j)}`. -/
def subPl (h m k j : ℕ) (p : Pl h m k (j + 1)) (x : Pts h) (a b : ℕ) : Pl h m k j :=
  (p.1, p.2.1, ofs (up h m k j p.2.2) (offP h x) + a • unit _ p.1 + b • unit _ p.2.1)

open Classical in
/-- **The weights** `w_j(p', q)`, `p'` a plaquette of `T^{(j)}`, `q` one of `T^{(0)}`. -/
def wLoc (h m k : ℕ) : (j : ℕ) → Pl h m k j → Pl h m k 0 → ℝ
  | 0 => fun p q => if p = q then 1 else 0
  | j + 1 => fun p q => (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1), wLoc h m k j (subPl h m k j p x a b) q

lemma wLoc_nonneg (h m k : ℕ) : ∀ j p q, 0 ≤ wLoc h m k j p q
  | 0, p, q => by simp only [wLoc]; split_ifs <;> norm_num
  | j + 1, p, q => by
      simp only [wLoc]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => wLoc_nonneg h m k j _ q)

/-- **The localised energy**: for a chain of line averages, `|(∂W_j)(p')|² ≤ Σ_q w_j(p', q)|(∂W_0)(q)|²`. -/
theorem circ_le_wLoc (h m k : ℕ) (W : (j : ℕ) → Form1 N (nn h m k j))
    (hW : ∀ j, j < k → W (j + 1) = tstep h m k j (W j)) :
    ∀ j, j ≤ k → ∀ p : Pl h m k j,
      hs2 (circ (W j) p.1 p.2.1 p.2.2) ≤ ∑ q : Pl h m k 0, wLoc h m k j p q * hs2 (circ (W 0) q.1 q.2.1 q.2.2)
  | 0, _, p => by
      classical
      simp only [wLoc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact le_rfl
  | j + 1, hj, p => by
      have hstep := hs2_circ_tstep_le h m k j (by omega) (W j) p.1 p.2.1 p.2.2
      rw [hW j (by omega)]
      refine hstep.trans ?_
      have ih := fun x a b => circ_le_wLoc h m k W hW j (by omega) (subPl h m k j p x a b)
      calc (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1),
            ∑ b ∈ Finset.range (2 * h + 1),
              hs2 (circ (W j) p.1 p.2.1 (ofs (up h m k j p.2.2) (offP h x) + a • unit _ p.1 + b • unit _ p.2.1))
          ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1),
            ∑ b ∈ Finset.range (2 * h + 1), ∑ q : Pl h m k 0,
              wLoc h m k j (subPl h m k j p x a b) q * hs2 (circ (W 0) q.1 q.2.1 q.2.2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ih x a b
        _ = ∑ q : Pl h m k 0, wLoc h m k (j + 1) p q * hs2 (circ (W 0) q.1 q.2.1 q.2.2) := by
            simp only [wLoc, Finset.mul_sum, Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun q _ => ?_
            ring

/-- The blocks, shifted by `ae_μ + be_ν`, cover `T^{(j)}` `L²` times. -/
lemma sum_blocks_shift (h m k j : ℕ) (hj : j < k) (g : Site (nn h m k j) → ℝ) (μ ν : Fin 4) :
    ∑ y : Site (nn h m k (j + 1)), ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
      g (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) =
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 * ∑ z, g z := by
  have hbij := blockDec_bijective h m k j hj
  calc ∑ y : Site (nn h m k (j + 1)), ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
        g (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)
      = ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
          ∑ p : Site (nn h m k (j + 1)) × Pts h,
            g (ofs (up h m k j p.1) (offP h p.2) + a • unit _ μ + b • unit _ ν) := by
        rw [← Fintype.sum_prod_type' (f := fun (i : Site (nn h m k (j + 1))) (x : Pts h) =>
          ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
            g (ofs (up h m k j i) (offP h x) + a • unit _ μ + b • unit _ ν))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1), ∑ z : Site (nn h m k j), g z := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Function.Bijective.sum_comp hbij (fun z => g (z + a • unit _ μ + b • unit _ ν))]
        exact Fintype.sum_equiv (Equiv.addRight (a • unit _ μ + b • unit _ ν)) _ _ fun z => by
          simp [add_assoc]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

/-- **The columns of the weights sum to `1`**: `Σ_{p'} w_j(p', q) = 1`. -/
theorem sum_wLoc (h m k : ℕ) : ∀ j, j ≤ k → ∀ q : Pl h m k 0, ∑ p : Pl h m k j, wLoc h m k j p q = 1
  | 0, _, q => by
      classical
      simp [wLoc]
  | j + 1, hj, q => by
      have ih := sum_wLoc h m k j (by omega) q
      simp only [wLoc]
      rw [← Finset.mul_sum]
      have e : ∑ p : Pl h m k (j + 1), ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
          wLoc h m k j (subPl h m k j p x a b) q = ((2 * h + 1 : ℕ) : ℝ) ^ 2 * ∑ p : Pl h m k j, wLoc h m k j p q := by
        simp only [Fintype.sum_prod_type, subPl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [← Finset.mul_sum]
        exact sum_blocks_shift h m k j (by omega) (fun z => wLoc h m k j (μ, ν, z) q) μ ν
      rw [e, ih, mul_one]
      have : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by positivity
      field_simp

/-! ### The support of the weights -/

/-- The fine site of a site of `T^{(j)}`. -/
def upTo (h m k : ℕ) : (j : ℕ) → Site (nn h m k j) → Site (nn h m k 0)
  | 0 => id
  | j + 1 => fun y => upTo h m k j (up h m k j y)

lemma upTo_add (h m k : ℕ) : ∀ j, j ≤ k → ∀ a b : Site (nn h m k j),
    upTo h m k j (a + b) = upTo h m k j a + upTo h m k j b
  | 0, _, a, b => rfl
  | j + 1, hj, a, b => by
      simp only [upTo]
      rw [LevelsBridge.up_add h m k j (by omega), upTo_add h m k j (by omega)]

/-- `upTo` as an additive map. -/
def upToHom (h m k j : ℕ) (hj : j ≤ k) : Site (nn h m k j) →+ Site (nn h m k 0) :=
  AddMonoidHom.mk' (upTo h m k j) (upTo_add h m k j hj)

lemma upTo_unit (h m k : ℕ) : ∀ j, j ≤ k → ∀ σ : Fin 4,
    upTo h m k j (unit (nn h m k j) σ) = (2 * h + 1) ^ j • unit (nn h m k 0) σ
  | 0, _, σ => by simp [upTo]
  | j + 1, hj, σ => by
      simp only [upTo]
      rw [up_unit]
      have e := map_nsmul (upToHom h m k j (by omega)) (2 * h + 1) (unit (nn h m k j) σ)
      simp only [upToHom, AddMonoidHom.mk'_apply] at e
      rw [e, upTo_unit h m k j (by omega), smul_smul, pow_succ, mul_comm]

lemma ofs_eq_add_sum {n : ℕ} [NeZero n] (y : Site n) (e : Fin 4 → ℤ) : ofs y e = y + ∑ σ, (e σ) • unit n σ := by
  funext τ
  simp only [ofs, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, unit, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [zsmul_eq_mul, mul_one]

lemma upTo_ofs (h m k j : ℕ) (hj : j ≤ k) (z : Site (nn h m k j)) (w : Fin 4 → ℤ) :
    upTo h m k j (ofs z w) = ofs (upTo h m k j z) (((2 * h + 1 : ℕ) : ℤ) ^ j • w) := by
  rw [ofs_eq_add_sum, ofs_eq_add_sum]
  have e := map_add (upToHom h m k j hj) z (∑ σ, (w σ) • unit (nn h m k j) σ)
  simp only [upToHom, AddMonoidHom.mk'_apply] at e
  rw [e]
  congr 1
  have e2 := map_sum (upToHom h m k j hj) (fun σ => (w σ) • unit (nn h m k j) σ) Finset.univ
  simp only [upToHom, AddMonoidHom.mk'_apply] at e2
  rw [e2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e3 := map_zsmul (upToHom h m k j hj) (w σ) (unit (nn h m k j) σ)
  simp only [upToHom, AddMonoidHom.mk'_apply] at e3
  rw [e3, upTo_unit h m k j hj, Pi.smul_apply, smul_eq_mul, ← natCast_zsmul, smul_smul]
  congr 1
  push_cast
  ring

/-- The half-sides `H_j = (L^j − 1)/2` of the blocks of `T^{(j)}` in `T^{(0)}`. -/
def Hs (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Hs h j + (2 * h + 1) ^ j * h

/-- The offsets of the base points of the plaquettes of `T^{(0)}` under a plaquette of the plane `(μ, ν)`
of `T^{(j)}`. -/
def InPlBox (h j : ℕ) (μ ν : Fin 4) (d : Fin 4 → ℤ) : Prop :=
  ∀ σ, -(Hs h j : ℤ) ≤ d σ ∧ d σ ≤ (if σ = μ ∨ σ = ν then 3 else 1) * (Hs h j : ℤ)

/-- **The support of the weights**: `w_j(p', q) ≠ 0` for `p' = (μ, ν, y)`, `μ ≠ ν`, only if `q` is a plaquette of
the plane `(μ, ν)` based at a point `upTo y + d` with `d` in the box of `p'`. -/
theorem wLoc_support (h m k : ℕ) : ∀ j, j ≤ k → ∀ (p : Pl h m k j) (q : Pl h m k 0), p.1 ≠ p.2.1 →
    wLoc h m k j p q ≠ 0 →
    q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ ∃ d, InPlBox h j p.1 p.2.1 d ∧ q.2.2 = ofs (upTo h m k j p.2.2) d
  | 0, _, p, q, _, hw => by
      classical
      simp only [wLoc] at hw
      split_ifs at hw with he
      · subst he
        refine ⟨rfl, rfl, 0, fun σ => by simp [Hs], ?_⟩
        funext σ; simp [ofs, upTo]
      · exact absurd rfl hw
  | j + 1, hj, p, q, hμν, hw => by
      simp only [wLoc] at hw
      have hsum : ∑ x : Pts h, ∑ a ∈ Finset.range (2 * h + 1), ∑ b ∈ Finset.range (2 * h + 1),
          wLoc h m k j (subPl h m k j p x a b) q ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      obtain ⟨a, ha, hxa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨b, hb, hxab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxa
      simp only [Finset.mem_range] at ha hb
      obtain ⟨h1, h2, d, hd, hq⟩ := wLoc_support h m k j (by omega) _ q hμν hxab
      refine ⟨h1, h2, ?_⟩
      set w : Fin 4 → ℤ := offP h x + Pi.single p.1 (a : ℤ) + Pi.single p.2.1 (b : ℤ) with hw'
      have hz : (subPl h m k j p x a b).2.2 = ofs (up h m k j p.2.2) w := by
        simp only [subPl, hw', ofs_add_single, natCast_zsmul]
      refine ⟨((2 * h + 1 : ℕ) : ℤ) ^ j • w + d, fun σ => ?_, ?_⟩
      · have hx' := offP_inM h x σ
        have hdσ : -(Hs h j : ℤ) ≤ d σ ∧ d σ ≤ (if σ = p.1 ∨ σ = p.2.1 then 3 else 1) * (Hs h j : ℤ) := hd σ
        set P : ℤ := ((2 * h + 1 : ℕ) : ℤ) ^ j with hPdef
        have hP : (0 : ℤ) ≤ P := by positivity
        have hHs : ((Hs h (j + 1) : ℕ) : ℤ) = (Hs h j : ℤ) + P * h := by
          simp only [Hs, hPdef]; push_cast; ring
        rw [hHs]
        have hval : (P • w + d) σ = P * w σ + d σ := by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hval]
        have hH0 : (0 : ℤ) ≤ Hs h j := Nat.cast_nonneg _
        by_cases hs1 : σ = p.1 <;> by_cases hs2 : σ = p.2.1
        · exact absurd (hs1.symm.trans hs2) hμν
        · have hwσ : w σ = offP h x σ + a := by
            simp [hw', Pi.add_apply, Pi.single_apply, hs1, hs2]
            exact fun h' => absurd h' hμν
          rw [if_pos (Or.inl hs1)] at hdσ ⊢
          have h1 : P * (-(h : ℤ)) ≤ P * w σ := mul_le_mul_of_nonneg_left (by rw [hwσ]; linarith [hx'.1]) hP
          have h2 : P * w σ ≤ P * (3 * h) := mul_le_mul_of_nonneg_left (by rw [hwσ]; omega) hP
          constructor <;> nlinarith [hdσ.1, hdσ.2]
        · have hwσ : w σ = offP h x σ + b := by
            simp [hw', Pi.add_apply, Pi.single_apply, hs1, hs2]
            exact fun h' => absurd h'.symm hμν
          rw [if_pos (Or.inr hs2)] at hdσ ⊢
          have h1 : P * (-(h : ℤ)) ≤ P * w σ := mul_le_mul_of_nonneg_left (by rw [hwσ]; linarith [hx'.1]) hP
          have h2 : P * w σ ≤ P * (3 * h) := mul_le_mul_of_nonneg_left (by rw [hwσ]; omega) hP
          constructor <;> nlinarith [hdσ.1, hdσ.2]
        · have hwσ : w σ = offP h x σ := by
            simp [hw', Pi.add_apply, Pi.single_apply, hs1, hs2]
          rw [if_neg (by tauto)] at hdσ ⊢
          have h1 : P * (-(h : ℤ)) ≤ P * w σ := mul_le_mul_of_nonneg_left (by rw [hwσ]; linarith [hx'.1]) hP
          have h2 : P * w σ ≤ P * h := mul_le_mul_of_nonneg_left (by rw [hwσ]; linarith [hx'.2]) hP
          constructor <;> nlinarith [hdσ.1, hdσ.2]
      · rw [hq, hz]
        simp only [upTo]
        rw [upTo_ofs h m k j (by omega)]
        funext σ
        simp only [ofs, Pi.add_apply]
        push_cast
        ring

end RetainedUnit
end CoreLean
