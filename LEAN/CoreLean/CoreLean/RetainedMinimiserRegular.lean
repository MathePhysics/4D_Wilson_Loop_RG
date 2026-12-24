module

public import CoreLean.RetainedMinimiserRegularGrid
public import CoreLean.RetainedMinimiserRegularGauge
public import CoreLean.MinimiserRegularArith
public import CoreLean.LayerBonds

@[expose] public section

/-! The covering-gauge proof of corollary `cor:minimiser-regular`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "RealCover" => Fin 4 → ℝ

private theorem minimiser_spacing (S : SeqDom) (j : ℕ) :
    sp S.L S.k j = (S.L : ℝ)^j * a0 S := rfl

private theorem minimiser_side (S : SeqDom) (m j : ℕ) (B : CoverGridBox) :
    a0 S * ((S.L^m * S.L^j : ℕ) : ℝ) * B.cells 0 =
      (B.cells 0 : ℝ) * (S.L : ℝ)^m * sp S.L S.k j := by
  rw [minimiser_spacing]
  push_cast
  ring

private theorem minimiser_proj_mem (S : SeqDom) (x : CoverSite) (j : ℕ) :
    minimalOrbitCoverProjection S (fun i => a0 S * (x i : ℝ)) ∈ S.Ω j ↔
      Blocks.proj x ∈ S.toDomSeq.Ω j := by
  rw [← minimalOrbit_coverProjection_reduce]
  exact S.mem_toDomSeq_Ω.symm

private theorem minimiser_cover_constant {s s' a a' α : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (haa' : a ≤ a') (hα : 0 ≤ α) (hs' : s' ≤ 2*s) :
    (s'/a') * (α/2) ≤ (s/a)*α := by
  have ha' := ha.trans_le haa'
  have h₁ : s'/a' ≤ (2*s)/a' := div_le_div_of_nonneg_right hs' ha'.le
  have h₂ : (2*s)/a' ≤ (2*s)/a := div_le_div_of_nonneg_left (by positivity) ha haa'
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (show 0 ≤ α/2 by positivity)
  calc
    s'/a'*(α/2) ≤ (2*s)/a*(α/2) := h₃
    _ = s/a*α := by ring

/-- Class-cube regularity using the covering estimates on the local support. -/
theorem retained_minimiser_regular_on (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (W : Set (Tor (ellT S.L S.mT))) (m₁ R₂ : ℕ) (aV₁ B₃ ε₁ : ℝ) :
    S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → 1 ≤ R₂ →
    0 ≤ ε₁ → ε₁ ≤ aV₁ → 1 ≤ B₃ →
    40 * (S.L : ℝ)^S.mM * ε₁ ≤ aV₁ * R₂ * (S.L : ℝ)^m₁ →
    (∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
      let M₁ := S.L ^ m₁
      let width := M₁ * S.L ^ j
      let a := sp S.L S.k j
      let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
      let margin := 2 * R₂ * width
      2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε₁ ≤ 2 * aV₁ * R₂ * M₁ * a →
      (∃ x ∈ minimalOrbitCoverBox (a0 S) B width 0, minimalOrbitCoverProjection S x ∈ S.Ω j) →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
        minimalOrbitCoverProjection S x ∈ (S.Ω (j - 1) \ S.Ω (j + 1)) ∩ W) →
      ∃ (u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ),
        MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * (B₃ * ε₁ / 2)) A u) →
    ∀ j ≤ S.k, ∀ (c : CoverSite) (s : ℕ),
      S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s →
      (∀ x : Fin 4 → ℝ,
        (∀ i, a0 S * ((c i : ℝ) - 1/2) - 26 * (S.L : ℝ)^S.mM * sp S.L S.k j ≤ x i ∧
          x i ≤ a0 S * ((c i : ℝ) + s - 1/2) + 26 * (S.L : ℝ)^S.mM * sp S.L S.k j) →
        minimalOrbitCoverProjection S x ∈ W) →
      RetainedMinimiserRegularOnCube G S U j c s (B₃ * ε₁) := by
  intro hM hR hR₂ hε _ hB₃ hBudget hCover j hj c s hClass hW
  let M₁ : ℝ := (S.L : ℝ)^m₁
  let M : ℝ := (S.L : ℝ)^S.mM
  let L : ℝ := S.L
  let a := sp S.L S.k j
  let a' := sp S.L S.k (j+1)
  let side : ℝ := a0 S * s
  let w := S.L^m₁ * S.L^j
  let w' := S.L^m₁ * S.L^(j+1)
  let margin := 2*R₂*w
  let margin' := 2*R₂*w'
  let m : ℝ := 2*(R₂ : ℝ)*M₁
  have hL₁ : 1 ≤ L := by
    change (1 : ℝ) ≤ S.L
    exact_mod_cast S.Lpos
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  have hM₁ : 1 ≤ M₁ := one_le_pow₀ hL₁
  have hMR : L * R₂ * M₁ ≤ M := by
    dsimp only [L,M,M₁]
    exact_mod_cast hM
  have hRr : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
  have hR₂r : (1 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
  have hRM₁ : 1 ≤ (R₂ : ℝ)*M₁ :=
    hM₁.trans (le_mul_of_one_le_left (zero_le_one.trans hM₁) hR₂r)
  have hLM : L ≤ M := by
    have h := le_mul_of_one_le_right hL₀.le hRM₁
    rw [← mul_assoc] at h
    exact h.trans hMR
  have hMp : 0 < M := hL₀.trans_le hLM
  have ha : 0 < a := Lattices.sp_pos S.Lpos j
  have ha' : a' = L * a := SeqDom.sp_succ S.L S.k j
  have haa' : a ≤ a' := by rw [ha']; exact le_mul_of_one_le_left ha.le hL₁
  have hNonneg : 0 ≤ B₃*ε₁ := mul_nonneg (zero_le_one.trans hB₃) hε
  have hmM : m₁ ≤ S.mM := by
    by_contra! h
    have h₁ : (S.L : ℝ)^S.mM < (S.L : ℝ)^m₁ := by
      apply pow_lt_pow_right₀ _ h
      exact_mod_cast (show 1 < S.L from lt_of_lt_of_le (by decide : 1 < 3) S.three_le_L)
    have hLR : 1 ≤ L * R₂ := hL₁.trans (le_mul_of_one_le_right hL₀.le hR₂r)
    have h₂ : M₁ ≤ L * R₂ * M₁ := le_mul_of_one_le_left (zero_le_one.trans hM₁) hLR
    exact h₁.not_ge (h₂.trans hMR)
  obtain ⟨B,hCube,hSide,hFine⟩ := minimiser_class_grid_box S m₁ j hmM c s hClass
  have hw : Odd w := (S.L_odd.pow).mul (S.L_odd.pow)
  have hw' : Odd w' := (S.L_odd.pow).mul (S.L_odd.pow)
  have hw'p : 0 < w' := Nat.mul_pos (pow_pos S.Lpos _) (pow_pos S.Lpos _)
  have hSideB : side = (B.cells 0 : ℝ)*M₁*a := by
    have h := minimiser_side S m₁ j B
    have hc : (w : ℝ) * B.cells 0 = (s : ℝ) := by exact_mod_cast hSide
    change a0 S * (w : ℝ) * B.cells 0 = _ at h
    change a0 S * (s : ℝ) = _
    rw [← hc,← mul_assoc,h]
  have hSide₀ : 0 ≤ side := mul_nonneg (a0_pos S).le (Nat.cast_nonneg _)
  have hK : side/a = (s : ℝ)/(S.L : ℝ)^j := by
    change a0 S * (s : ℝ) / sp S.L S.k j = _
    rw [minimiser_spacing,mul_comm (a0 S),mul_div_mul_right _ _ (a0_pos S).ne']
  have hSlo : 10*M*a ≤ side := by
    have hc : 10 * S.L^S.mM * S.L^j ≤ s := hClass.2.2.1
    have h := mul_le_mul_of_nonneg_left (show (10 : ℝ)*M*(S.L : ℝ)^j ≤ s by
      dsimp only [M]; exact_mod_cast hc) (a0_pos S).le
    change _ ≤ a0 S * (s : ℝ)
    rw [show a = (S.L : ℝ)^j * a0 S from minimiser_spacing S j]
    nlinarith only [h]
  have hShi : side ≤ 20*M*a := by
    have hc : s ≤ 20 * S.L^S.mM * S.L^j := hClass.2.2.2.1
    have h := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (20 : ℝ)*M*(S.L : ℝ)^j by
      dsimp only [M]; exact_mod_cast hc) (a0_pos S).le
    change a0 S * (s : ℝ) ≤ _
    rw [show a = (S.L : ℝ)^j * a0 S from minimiser_spacing S j]
    nlinarith only [h]
  have hm := MinimiserRegularArith.m_bound hL₀ ha.le hMR
  have hm₁ : m ≤ 2*M/L := hm.1
  have hm₂ : m*a' ≤ 2*M*a := by rw [ha']; exact hm.2
  have hmarg : a0 S * (margin : ℝ) = m*a := by
    simp only [margin,w,m,M₁,a,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,minimiser_spacing]
    ring
  have hmarg' : a0 S * (margin' : ℝ) = m*a' := by
    simp only [margin',w',m,M₁,a',Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,minimiser_spacing]
    ring
  have hw'phys : a0 S * (w' : ℝ) = M₁*a' := by
    simp only [w',M₁,a',Nat.cast_mul,Nat.cast_pow,minimiser_spacing]
    ring
  have ha₀a : a0 S ≤ a := by
    rw [show a = (S.L : ℝ)^j * a0 S from minimiser_spacing S j]
    exact le_mul_of_one_le_left (a0_pos S).le (one_le_pow₀ hL₁)
  have hFour : (4*M/L) * L ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    rw [div_mul_cancel₀ _ hL₀.ne',Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) hMp.le
  have hTwentySeven : (27*M/L) * L ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    rw [div_mul_cancel₀ _ hL₀.ne',Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right hRr hMp.le
  obtain ⟨x,hx,hxj,hxout⟩ := hClass.2.2.2.2.2
  let xR : RealCover := fun i => a0 S * (x i : ℝ)
  have hxR : xR ∈ minimalOrbitCoverBox (a0 S) B w 0 :=
    minimalOrbit_coverBox_mem_of_fine S B (hFine.symm ▸ hx)
  have hxRj : minimalOrbitCoverProjection S xR ∈ S.Ω j :=
    (minimiser_proj_mem S x j).2 hxj
  have hxRout : minimalOrbitCoverProjection S xR ∉ S.Ω (j+1) :=
    fun hy => hxout ((minimiser_proj_mem S x _).1 hy)
  have hWnear (y : RealCover) (q : CoverSite) (hq : q ∈ Blocks.Box c s)
      (hNear : ∀ i, |y i - a0 S * (q i : ℝ)| ≤ 26*M*a) :
      minimalOrbitCoverProjection S y ∈ W := by
    apply hW y
    intro i
    obtain ⟨hLo,hHi⟩ := hq i
    have hl : (c i : ℝ) ≤ q i := by exact_mod_cast hLo
    have hu : (q i : ℝ) ≤ (c i : ℝ) + s - 1 := by
      have hi : q i ≤ c i + (s : ℤ) - 1 := by omega
      exact_mod_cast hi
    have ⟨hLower,hUpper⟩ := abs_le.mp (hNear i)
    have h₀ := mul_le_mul_of_nonneg_left hl (a0_pos S).le
    have h₁ := mul_le_mul_of_nonneg_left hu (a0_pos S).le
    exact ⟨by nlinarith only [hLower,h₀,(a0_pos S).le],
      by nlinarith only [hUpper,h₁,(a0_pos S).le]⟩
  apply minimiser_cover_gauge_regularity S U B w j c s hFine
  by_cases hNext : ∃ z ∈ minimalOrbitCoverBox (a0 S) B w margin,
      minimalOrbitCoverProjection S z ∈ S.Ω (j+1)
  · obtain ⟨z,hz,hzNext⟩ := hNext
    have hj' : j+1 ≤ S.k := by
      by_contra! h
      rw [S.Ω_top (j+1) h] at hzNext
      exact hzNext
    obtain ⟨B',hCube',hBoxSub,hz',hSideMono,hSideLe⟩ :=
      minimiser_coverBox_enlarge S B w margin w' hw'p hCube z hz
    let side' : ℝ := (B'.cells 0 : ℝ)*M₁*a'
    have hSideB' : side' = a0 S * (w' : ℝ) * B'.cells 0 :=
      (minimiser_side S m₁ (j+1) B').symm
    have hSmallSide : side ≤ side' := by
      have h₁ : (w : ℝ)*B.cells 0 ≤ (w' : ℝ)*B'.cells 0 := by exact_mod_cast hSideMono
      have h₂ := mul_le_mul_of_nonneg_left h₁ (a0_pos S).le
      rw [← mul_assoc,← mul_assoc,minimiser_side S m₁ j B,← hSideB',← hSideB] at h₂
      exact h₂
    have hLargeSide : side' ≤ side + (2*M/L)*a + 2*M₁*L*a := by
      have h₁ : (w' : ℝ)*B'.cells 0 ≤ (w : ℝ)*B.cells 0 + margin + 2*w' := by
        exact_mod_cast hSideLe
      have h₂ := mul_le_mul_of_nonneg_left h₁ (a0_pos S).le
      rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← hSideB',minimiser_side S m₁ j B,
        ← hSideB,hmarg] at h₂
      have h₃ := mul_le_mul_of_nonneg_right hm₁ ha.le
      rw [show a0 S * (2 * (w' : ℝ)) = 2 * (a0 S * (w' : ℝ)) by ring,hw'phys,ha'] at h₂
      nlinarith only [h₂,h₃]
    have hSideBounds := MinimiserRegularArith.second_case_side hL₁ ha.le hR₂r
      (zero_le_one.trans hM₁) hMR hSlo hShi hLargeSide
    have h'lo : m*a' ≤ side' := by
      nlinarith only [hm₂,hSlo,hSmallSide,show 0 ≤ M*a by positivity]
    have h'hi : side'*ε₁ ≤ 2*aV₁*R₂*M₁*a' := by
      have h₁ := mul_le_mul_of_nonneg_right hSideBounds.2.2.1 hε
      have h₂ := MinimiserRegularArith.second_case_condition hL₁ hMp.le hε hBudget
      have h₃ := mul_le_mul_of_nonneg_right h₂ (ha.trans_le haa').le
      have h₄ : (M/L)*a' = M*a := by rw [ha']; field_simp [hL₀.ne']
      rw [show 24*(M/L)*ε₁*a' = 24*((M/L)*a')*ε₁ by ring,h₄] at h₃
      nlinarith only [h₁,h₃]
    have h26 : side' + a0 S * (margin' : ℝ) ≤ 26*M*a := by
      rw [hmarg']
      nlinarith only [hSideBounds.2.2.1,hm₂]
    have h26Nonneg : 0 ≤ 26*M*a := by positivity
    have hDistReal (y t : RealCover)
        (hy : y ∈ minimalOrbitCoverBox (a0 S) B' w' margin')
        (ht : t ∈ minimalOrbitCoverBox (a0 S) B' w' 0) (i : Fin 4) :
        |y i - t i| ≤ 26*M*a := by
      apply (minimiser_coverBox_diameter S B' w' margin' 0 hCube' y t hy ht i).trans
      rw [Nat.cast_zero,add_zero,mul_add,← mul_assoc,← hSideB']
      exact h26
    have hDist (y t : RealCover)
        (hy : y ∈ minimalOrbitCoverBox (a0 S) B' w' margin')
        (ht : t ∈ minimalOrbitCoverBox (a0 S) B' w' 0) :
        dist (minimalOrbitCoverProjection S y) (minimalOrbitCoverProjection S t) ≤ 26*M*a :=
      minimiser_coverProjection_dist_le S y t h26Nonneg (hDistReal y t hy ht)
    have hSupport (y : RealCover) (hy : y ∈ minimalOrbitCoverBox (a0 S) B' w' margin') :
        minimalOrbitCoverProjection S y ∈ W := hWnear y x hx (hDistReal y xR hy (hBoxSub hxR))
    have hEnclosed : ∀ y ∈ minimalOrbitCoverBox (a0 S) B' w' margin',
        minimalOrbitCoverProjection S y ∈ S.Ω ((j+1)-1) \ S.Ω ((j+1)+1) := by
      intro y hy
      constructor
      · apply S.layer_bonds_i hTwentySeven hj' hzNext
        apply (hDist y z hy hz').trans_lt
        change 26*M*a < 27*M/L*a'
        rw [ha',show 27*M/L*(L*a) = 27*M*a by field_simp [hL₀.ne']]
        nlinarith only [mul_pos hMp ha]
      · intro hyNext
        by_cases hj'' : j+2 ≤ S.k
        · have hsep := S.sep (j+1) (by omega) (by omega) ⟨_,hxRout⟩ ⟨_,hyNext⟩
          have hsepDist : setDist (S.Ω (j+1))ᶜ (S.Ω ((j+1)+1)) ≤
              dist (minimalOrbitCoverProjection S xR) (minimalOrbitCoverProjection S y) :=
            setDist_le (show minimalOrbitCoverProjection S xR ∈ (S.Ω (j+1))ᶜ from hxRout) hyNext
          have hNear := hDist y xR hy (hBoxSub hxR)
          rw [dist_comm] at hNear
          have hfar : 26*M*a < ((S.R * S.L^S.mM : ℕ) : ℝ) * a' := by
            rw [Nat.cast_mul,Nat.cast_pow]
            have h₁ := mul_le_mul_of_nonneg_right hRr (mul_nonneg hMp.le (ha.trans_le haa').le)
            have h₂ := mul_le_mul_of_nonneg_left haa' (show 0 ≤ 27*M by positivity)
            nlinarith only [h₁,h₂,mul_pos hMp ha]
          exact (not_lt_of_ge hNear) (hfar.trans_le (hsep.le.trans hsepDist))
        · rw [S.Ω_top ((j+1)+1) (by omega)] at hyNext
          exact hyNext
    obtain ⟨u,A,hGau⟩ := hCover (j+1) hj' B' hCube'
      (by simpa only [Nat.cast_pow] using h'lo) (by simpa only [Nat.cast_pow] using h'hi)
      ⟨z,hz',hzNext⟩ (fun y hy => ⟨hEnclosed y hy, hSupport y hy⟩)
    have hSub : B.fineSites w 0 ⊆ B'.fineSites w' 0 := by
      intro y hy
      exact (minimiser_coverBox_iff_fineSites S B' w' 0 hw' y).1
        (hBoxSub (minimalOrbit_coverBox_mem_of_fine S B hy))
    have hK' := minimiser_cover_constant hSide₀ ha haa' hNonneg
      (show side' ≤ 2*side from by linarith only [hSideBounds.1,hSideBounds.2.1,hSide₀])
    rw [hK] at hK'
    exact ⟨u,A,minimiser_cover_gauge_restrict S U B B' w w' j (j+1) A u hSub haa' hK'
      (by simpa only [Nat.cast_pow] using hGau)⟩
  · have hThree : 3*M/L < 4*M/L := by
      apply (div_lt_div_iff_of_pos_right hL₀).2
      linarith only [hMp]
    have hGeom : a0 S * ((margin : ℝ)+1) ≤ (3*M/L)*a := by
      rw [mul_add,hmarg,mul_one]
      have h₁ := mul_le_mul_of_nonneg_right hm₁ ha.le
      have h₂ : a ≤ (M/L)*a :=
        le_mul_of_one_le_left ha.le ((one_le_div hL₀).2 hLM)
      have h₃ : (2*M/L)*a + (M/L)*a = (3*M/L)*a := by ring
      linarith only [ha₀a,h₁,h₂,h₃]
    have hEnclosed : ∀ y ∈ minimalOrbitCoverBox (a0 S) B w margin,
        minimalOrbitCoverProjection S y ∈ S.Ω (j-1) \ S.Ω (j+1) := by
      intro y hy
      refine ⟨?_,fun h => hNext ⟨y,hy,h⟩⟩
      obtain ⟨q,hq,hDist⟩ := minimiser_coverBox_near_site S B w margin hw y hy
      have hqj : minimalOrbitCoverProjection S (fun i => a0 S * (q i : ℝ)) ∈ S.Ω j :=
        (minimiser_proj_mem S q j).2 (hClass.2.2.2.2.1 q (hFine ▸ hq)).1
      apply S.layer_bonds_i hFour hj hqj
      have hMargin : 0 ≤ a0 S * ((margin : ℝ)+1) :=
        mul_nonneg (a0_pos S).le (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      apply lt_of_le_of_lt (minimiser_coverProjection_dist_le S y _ hMargin hDist)
      exact hGeom.trans_lt (mul_lt_mul_of_pos_right hThree ha)
    have hSupport (y : RealCover) (hy : y ∈ minimalOrbitCoverBox (a0 S) B w margin) :
        minimalOrbitCoverProjection S y ∈ W := by
      obtain ⟨q,hq,hDist⟩ := minimiser_coverBox_near_site S B w margin hw y hy
      apply hWnear y q (hFine ▸ hq)
      intro i
      refine (hDist i).trans (hGeom.trans ?_)
      have hRat : 3*M/L ≤ 26*M := by
        apply (div_le_iff₀ hL₀).2
        nlinarith only [mul_nonneg hMp.le (sub_nonneg.mpr hL₁),hMp.le]
      exact mul_le_mul_of_nonneg_right hRat ha.le
    have hmLe : m ≤ M := by
      have hTwo : (2 : ℝ) ≤ L := by
        change (2 : ℝ) ≤ S.L
        exact_mod_cast (show 2 ≤ S.L from le_trans (by decide : 2 ≤ 3) S.three_le_L)
      exact hm₁.trans ((div_le_iff₀ hL₀).2 (by nlinarith only [mul_le_mul_of_nonneg_right hTwo hMp.le]))
    have hFirst := MinimiserRegularArith.first_case ha.le hε hmLe hMp.le hSlo hShi hBudget
    rw [hSideB] at hFirst
    obtain ⟨u,A,hGau⟩ := hCover j hj B hCube
      (by simpa only [Nat.cast_pow] using hFirst.1) (by simpa only [Nat.cast_pow] using hFirst.2)
      ⟨xR,hxR,hxRj⟩ (fun y hy => ⟨hEnclosed y hy, hSupport y hy⟩)
    have hK' := minimiser_cover_constant hSide₀ ha (le_refl a) hNonneg
      (show side ≤ 2*side by linarith only [hSide₀])
    have hGau' : MinimalOrbitCubeGauge (G := G) S U B w j (side/a*(B₃*ε₁/2)) A u := by
      rw [hSideB]
      simpa only [Nat.cast_pow] using hGau
    rw [show side/a*(B₃*ε₁) = (s : ℝ)/(S.L : ℝ)^j*(B₃*ε₁) by rw [hK]] at hK'
    exact ⟨u,A,minimiser_cover_gauge_restrict S U B B w w j j A u (subset_refl _) (le_refl a) hK' hGau'⟩

/-- The field furnished with the covering gauges of the minimiser
theorem is second-order regular on the class of cubes of the given sequence. -/
theorem retained_minimiser_regular (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (m₁ R₂ : ℕ) (aV₁ B₃ ε₁ : ℝ) :
    RetainedMinimiserRegularCorollary G S U m₁ R₂ aV₁ B₃ ε₁ := by
  intro hM hR hR₂ hε hεV hB₃ hBudget hCover j hj c s hClass
  refine retained_minimiser_regular_on G S U Set.univ m₁ R₂ aV₁ B₃ ε₁ hM hR hR₂ hε hεV hB₃ hBudget
    ?_ j hj c s hClass (fun _ _ => Set.mem_univ _)
  intro l hl B hCube M₁ width a side margin hSide hSmall hNear hRegion
  exact hCover l hl B hCube hSide hSmall hNear (fun x hx => (hRegion x hx).1)


end

end CoreLean.RetainedVariational
