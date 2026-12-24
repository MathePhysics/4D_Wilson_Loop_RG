module

public import CoreLean.RetainedBlockAverageTransports
public import CoreLean.RetainedBlockAverageExtension
public import CoreLean.SFCovDischarge

@[expose] public section

/-! Locality of the ordered transport through a single block. -/

namespace CoreLean.RelativeAverage

open LatticePaths LatticeKappa BlockPaths RegularAverages BoxGeometry MultiscaleAverages AverageHolo
  AxialReference AxialStraightLattice AxialRegular StraightExtension SFLocality SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private def singleLevel (h n l : ℕ) (z : Fin 4 → ℤ) : Prop :=
  LatticePaths.InBox (fun _ => -Hw h n l) (fun _ => Hw h n l) z

private theorem singleLevel_iff (h n l : ℕ) (z : Fin 4 → ℤ) :
    singleLevel h n l z ↔ Rg h n 0 l z ∧ Rg h n 0 l (z + Lz h ^ n • Pi.single 0 1) := by
  have hq : 0 ≤ Lz h ^ n := pow_nonneg (Lz_pos h).le n
  constructor
  · intro hz
    constructor
    · intro i
      obtain ⟨hlo, hhi⟩ := hz i
      change -Hw h n l ≤ z i at hlo
      change z i ≤ Hw h n l at hhi
      change -Hw h n l ≤ z i ∧ z i ≤ (if i = 0 ∨ i = 0 then Lz h ^ n else 0) + Hw h n l
      split_ifs <;> omega
    · intro i
      obtain ⟨hlo, hhi⟩ := hz i
      change -Hw h n l ≤ z i at hlo
      change z i ≤ Hw h n l at hhi
      by_cases hi : i = 0
      · subst i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
          true_or, ite_true]
        omega
      · simpa only [InR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi,
          mul_zero, add_zero, hi, or_self, ite_false, zero_add] using And.intro hlo hhi
  · rintro ⟨h₀, h₁⟩ i
    have hLo := (h₀ i).1
    by_cases hi : i = 0
    · subst i
      have hHi := (h₁ 0).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        true_or, ite_true] at hHi
      change -Hw h n l ≤ z 0 ∧ z 0 ≤ Hw h n l
      exact ⟨hLo, by omega⟩
    · refine ⟨hLo, ?_⟩
      have hHi := (h₀ i).2
      change z i ≤ (if i = 0 ∨ i = 0 then Lz h ^ n else 0) + Hw h n l at hHi
      simpa only [hi, or_self, ite_false, zero_add] using hHi

private theorem singleLevel_child {h n l : ℕ} {z v : Fin 4 → ℤ}
    (hz : singleLevel h n (l + 1) z) (hv : InM h v) :
    singleLevel h n l (z + Lz h ^ l • v) := by
  have ⟨h₀, h₁⟩ := (singleLevel_iff h n (l + 1) z).1 hz
  refine (singleLevel_iff h n l _).2 ⟨rg_bm h₀ hv, ?_⟩
  rw [add_right_comm]
  exact rg_bm h₁ hv

private theorem singleLevel_bond_child {h n l : ℕ} {z v : Fin 4 → ℤ} {i : Fin 4}
    (hz : singleLevel h n (l + 1) z) (hzi : singleLevel h n (l + 1) (z + Lz h ^ (l + 1) • Pi.single i 1))
    (hv : LatticePaths.InBox (loD h) (hiD h i i) v) :
    singleLevel h n l (z + Lz h ^ l • v) := by
  have ⟨h₀, h₁⟩ := (singleLevel_iff h n (l + 1) z).1 hz
  have ⟨hi₀, hi₁⟩ := (singleLevel_iff h n (l + 1) (z + Lz h ^ (l + 1) • Pi.single i 1)).1 hzi
  refine (singleLevel_iff h n l _).2 ⟨rg_of_bond h₀ hi₀ hv, ?_⟩
  rw [add_right_comm]
  exact rg_of_bond h₁ (by rwa [add_right_comm]) hv

private theorem singleLevel_box_bond {h n l t : ℕ} [NeZero t] (ht : 4 * h + 4 ≤ t)
    (y : Site t) {x : Fin 4 → ℤ} (hx : Lat (Lz h) (l + 1) x)
    (h₀ : singleLevel h n (l + 1) x)
    {i j : Fin 4} (h₁ : singleLevel h n (l + 1) (x + Lz h ^ (l + 1) • Pi.single i 1))
    {z : Site t} (hz : BoxBond (img h y l x) h i j z) :
    ∃ x', Lat (Lz h) l x' ∧ singleLevel h n l x' ∧
      singleLevel h n l (x' + Lz h ^ l • Pi.single j 1) ∧ z = img h y l x' := by
  obtain ⟨hm, hm'⟩ := box_bond ht hz
  let v := rep (img h y l x) h z
  have hxl := CoreLean.AxialStraightLattice.lat_le hx
  refine ⟨x + Lz h ^ l • v, lat_add_smul hxl v, singleLevel_bond_child h₀ h₁ hm, ?_, ?_⟩
  · rw [add_assoc, ← smul_add]
    exact singleLevel_bond_child h₀ h₁ hm'
  · rw [← img_add y hxl, StraightExtension.ofs_rep]

private theorem singleBlock_cone (h m k n : ℕ) (hn : n ≤ k) (c : Fin 4 → ℤ)
    (hT : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (P : Fin 4 → Site (nn h m k 0) → Prop)
    (hP : ∀ i z, z ∈ retainedAverageBlock h m k n c →
      z + unit (nn h m k 0) i ∈ retainedAverageBlock h m k n c → P i z) :
    let b := LevelsBridge.baseOf h m k c n
    ∀ l ≤ n, ∀ i x, Lat (Lz h) l x → singleLevel h n l x →
      singleLevel h n l (x + Lz h ^ l • Pi.single i 1) →
      ConeB h m k P l i (img h (b l) l x) := by
  intro b l
  induction l with
  | zero =>
    intro _ i x _ h₀ h₁
    have hImg : img h (b 0) 0 x = ofs (b 0) x := by
      unfold img
      exact congrArg (ofs (b 0)) (funext fun j => by simp [qt])
    apply hP i
    · rw [hImg]
      exact ⟨x, h₀, rfl⟩
    · rw [hImg, ← one_smul ℤ (unit (nn h m k 0) i), ← ofs_add_single]
      exact ⟨_, by simpa only [pow_zero, one_smul, singleLevel] using h₁, rfl⟩
  | succ l ih =>
    intro hl i x hx h₀ h₁ j z hz
    have hlk : l < k := by omega
    rw [LevelsBridge.up_img h m k b l hlk (LevelsBridge.base_up h m k c n l (by omega) hlk) x hx] at hz
    obtain ⟨x', hx', h₀', h₁', rfl⟩ := singleLevel_box_bond (hT l) (b l) hx h₀ h₁ hz
    exact ih (by omega) j x' hx' h₀' h₁'

private theorem VBchain_eq_of_cone (G : GaugeGroup N) (h m k : ℕ)
    (hT : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (U U' : Config N (nn h m k 0)) :
    ∀ l i z, ConeB h m k (fun μ x => U μ x = U' μ x) l i z →
      VBchain h m k G U l i z = VBchain h m k G U' l i z
  | 0, _, _, h => h
  | l + 1, i, z, hCone =>
    avgB_local G ((by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hT l))
      fun j v h₀ h₁ => VBchain_eq_of_cone G h m k hT U U' l j v (hCone j v ⟨h₀, h₁⟩)

private theorem WB_eq_of_singleLevel (h m k n : ℕ) (hT : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (b : ∀ l, Site (nn h m k l)) (V V' : ∀ l, Config N (nn h m k l))
    (hV : ∀ l ≤ n, ∀ i x, Lat (Lz h) l x → singleLevel h n l x →
      singleLevel h n l (x + Lz h ^ l • Pi.single i 1) →
      V l i (img h (b l) l x) = V' l i (img h (b l) l x)) :
    ∀ l ≤ n, ∀ x, Lat (Lz h) l x → singleLevel h n l x →
      ∀ p : Fin l → Pts h, WB h (nn h m k) b V l x p = WB h (nn h m k) b V' l x p := by
  intro l
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro hl x hx hxB p
    have hxl := CoreLean.AxialStraightLattice.lat_le hx
    have htrans : trans (V l) (img h (b l) l x) h (p 0) =
        trans (V' l) (img h (b l) l x) h (p 0) := by
      refine RelativeAverage.trans_local ((by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hT l)) ?_ (p 0)
      intro i z hz hz'
      let y := img h (b l) l x
      let v := rep y h z
      have hzI : z = img h (b l) l (x + Lz h ^ l • v) := by
        rw [← img_add (b l) hxl, StraightExtension.ofs_rep]
      have hStep : rep y h (z + unit (nn h m k l) i) = v + Pi.single i 1 :=
        StraightExtension.rep_succ (hT l) (μ := 0) (Or.inl hz) i
      rw [hzI]
      refine hV l (by omega) i _ (lat_add_smul hxl v) (singleLevel_child hxB hz) ?_
      rw [add_assoc, ← smul_add, ← hStep]
      exact singleLevel_child hxB hz'
    rw [WB, WB, htrans, ih (by omega) _ (lat_add_smul hxl _) (singleLevel_child hxB (offP_inM h _))]

/-- The actual composite transport only reads the initial bonds of its one block. -/
theorem retainedAverageTransport_congr_on_block (h m k n : ℕ) (hn : n ≤ k) (c : Fin 4 → ℤ)
    (hT : ∀ l, 4 * h + 4 ≤ nn h m k l) (U U' : Config N (nn h m k 0))
    (hU : ∀ i z, z ∈ retainedAverageBlock h m k n c →
      z + unit (nn h m k 0) i ∈ retainedAverageBlock h m k n c → U i z = U' i z)
    (p : Fin n → Pts h) :
    retainedAverageTransport h m k n c U p = retainedAverageTransport h m k n c U' p := by
  have hc := singleBlock_cone h m k n hn c hT (fun i z => U i z = U' i z) hU
  refine WB_eq_of_singleLevel h m k n hT (LevelsBridge.baseOf h m k c n)
    (Mpow h m k (fun _ => True) logM U) (Mpow h m k (fun _ => True) logM U') ?_
    n le_rfl 0 (fun _ => dvd_zero _) ?_ p
  · exact fun l hl i x hx h₀ h₁ => Mpow_local hT U U' l i _ (hc l hl i x hx h₀ h₁)
  · intro i
    simp [Hw_self]

/-- The reference transport with gauge-group averages has the same locality. -/
theorem retainedAverageGaugeTransport_congr_on_block (G : GaugeGroup N)
    (h m k n : ℕ) (hn : n ≤ k) (c : Fin 4 → ℤ)
    (hT : ∀ l, 4 * h + 4 ≤ nn h m k l) (U U' : Config N (nn h m k 0))
    (hU : ∀ i z, z ∈ retainedAverageBlock h m k n c →
      z + unit (nn h m k 0) i ∈ retainedAverageBlock h m k n c → U i z = U' i z)
    (p : Fin n → Pts h) :
    retainedAverageGaugeTransport G h m k n c U p = retainedAverageGaugeTransport G h m k n c U' p := by
  have hc := singleBlock_cone h m k n hn c hT (fun i z => U i z = U' i z) hU
  refine WB_eq_of_singleLevel h m k n hT (LevelsBridge.baseOf h m k c n)
    (VBchain h m k G U) (VBchain h m k G U') ?_ n le_rfl 0 (fun _ => dvd_zero _) ?_ p
  · exact fun l hl i x hx h₀ h₁ => VBchain_eq_of_cone G h m k hT U U' l i _ (hc l hl i x hx h₀ h₁)
  · intro i
    simp [Hw_self]

/-- The transport estimate on the adjacent pair of blocks used by the
level estimates. The relative field is globally small after extending it. -/
def TwoBlockAverageTransportEstimates (G : GaugeGroup N) (h : ℕ) : Prop :=
  ∃ c₄ C₁ C₃ : ℝ, 0 < c₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₃ ∧
    ∀ (m k n : ℕ), 0 < n → n ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)), IsGField G U →
    ∀ (A : Form1 N (nn h m k 0)) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c₄ → 0 ≤ α₁ → α₁ ≤ c₄ →
      (∀ i x, A i x ∈ G.lieC ∧ ‖A i x‖ ≤ α₁ / (((2 * h + 1 : ℕ) : ℝ) ^ n)) →
      (∀ i j x, Rg h n 0 0 x → Rg h n 0 0 (x + Pi.single i 1) →
        Rg h n 0 0 (x + Pi.single j 1) → Rg h n 0 0 (x + Pi.single i 1 + Pi.single j 1) →
        hs (((plaq U i j (ofs (LevelsBridge.baseOf h m k c n 0) x) : Matˣ) : Mat) - 1) ≤
          α₀ / (((2 * h + 1 : ℕ) : ℝ) ^ n)^2) →
      RetainedBlockAverageTransportClaims G h m k n c U A C₁ C₃ α₁
-- Extend the data before applying the two-block result, and transfer the transports back.
/-- Two-block level estimates suffice for the single-block transport theorem. -/
theorem retainedBlockAverageTransports_of_twoBlocks (G : GaugeGroup N) (h : ℕ)
    (hTwo : TwoBlockAverageTransportEstimates G h) : RetainedBlockAverageTransportsTheorem G h := by
  obtain ⟨c₄, C₁, C₃, hc₄, hC₁, hC₃, hEst⟩ := hTwo
  refine ⟨c₄, C₁, C₃, hc₄, hC₁, hC₃, ?_⟩
  intro m k n hn0 hn hT c U hU A α₀ α₁ hα₀ hα₀c hα₁ hα₁c B hP hA
  let y := LevelsBridge.baseOf h m k c n 0
  let H := (Hw h n 0).toNat
  let width := Lz h ^ n
  let β := α₀ / (((2 * h + 1 : ℕ) : ℝ) ^ n)^2
  let η := α₁ / (((2 * h + 1 : ℕ) : ℝ) ^ n)
  let cube := LatticePaths.InBox (fun _ : Fin 4 => -(H : ℤ)) (fun _ => (H : ℤ))
  have hH : (H : ℤ) = Hw h n 0 := Int.toNat_of_nonneg (Hw_nonneg (Nat.zero_le n))
  have hWidth : 1 ≤ width := one_le_pow₀ (Lz_one h)
  have hSize : 2 * (H : ℤ) + width < nn h m k 0 := by
    have hSide : 2 * width ≤ (nn h m k 0 : ℤ) := calc
      _ ≤ 2 * Lz h ^ (m + k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Lz_one h) (by omega)) (by norm_num)
      _ = _ := by simp [nn, Lz]
    have hTwoH := two_Hw h n 0
    rw [pow_zero, ← hH] at hTwoH
    change 2 * (H : ℤ) = width - 1 at hTwoH
    omega
  have hStep (z : Fin 4 → ℤ) (i : Fin 4) :
      ofs y (z + Pi.single i 1) = ofs y z + unit (nn h m k 0) i := by
    rw [ofs_add_single, one_smul]
  have hB : boxR y (fun _ => -(H : ℤ)) (fun _ => H) = B := by
    simp only [hH, B, retainedAverageBlock, y]
  have hUV (i : Fin 4) (z : Fin 4 → ℤ) (hz : cube z) (hz' : cube (z + Pi.single i 1)) :
      A i (ofs y z) ∈ G.lieC ∧ ‖A i (ofs y z)‖ ≤ η := by
    apply hA i
    · rw [← hB]
      exact ⟨z, hz, rfl⟩
    · rw [← hB, ← hStep]
      exact ⟨_, hz', rfl⟩
  obtain ⟨U', A', hU', hA', hAgree, hP'⟩ := exists_upperBlockExtension G y 0 H width
    (by omega) hSize U A hU (by positivity) (by positivity)
    (fun i j z hz => hP i j z (by rwa [hB] at hz)) hUV
  have hRg (z) (hz : Rg h n 0 0 z) :
      LatticePaths.InBox (fun _ : Fin 4 => -(H : ℤ))
        (fun k => (H : ℤ) + if k = 0 then width else 0) z := by
    intro i
    simpa only [hH, width, or_self, add_comm (Hw h n 0)] using hz i
  have hGood := hEst m k n hn0 hn hT c U' hU' A' α₀ α₁ hα₀ hα₀c hα₁ hα₁c
    hA' (fun i j z hz hi hj hij => hP' i j z (hRg z hz) (hRg _ hi) (hRg _ hj) (hRg _ hij))
  have hRestrict (i x) (hx : x ∈ B) (hxi : x + unit (nn h m k 0) i ∈ B) :
      U' i x = U i x ∧ A' i x = A i x := by
    rw [← hB] at hx hxi
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', hEq⟩ := hxi
    have hEq' : z + Pi.single i 1 = z' := by
      apply ofs_inj_lt y ((hStep z i).trans hEq)
      intro j
      obtain ⟨hl, hh⟩ := hz j
      obtain ⟨hl', hh'⟩ := hz' j
      change -(H : ℤ) ≤ z j at hl
      change z j ≤ (H : ℤ) at hh
      change -(H : ℤ) ≤ z' j at hl'
      change z' j ≤ (H : ℤ) at hh'
      by_cases hij : j = i
      · subst j
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact abs_lt.mpr (by constructor <;> omega)
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
        exact abs_lt.mpr (by constructor <;> omega)
    exact hAgree i z hz (hEq'.symm ▸ hz')
  refine ⟨fun lam => retained_Qpcomp_eq_transport_sum h m k n hn c (moveC U A) lam, fun p => ?_⟩
  have hComplex := retainedAverageTransport_congr_on_block h m k n hn c hT (moveC U' A') (moveC U A)
    (fun i x hx hxi => by
      rcases hRestrict i x hx hxi with ⟨h1, h2⟩
      simp only [moveC, h1, h2]) p
  have hReal := retainedAverageGaugeTransport_congr_on_block G h m k n hn c hT U' U
    (fun i x hx hxi => (hRestrict i x hx hxi).1) p
  simpa only [hComplex, hReal] using hGood.2 p

end

end CoreLean.RelativeAverage
