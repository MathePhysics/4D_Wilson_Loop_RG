module

public import CoreLean.RetainedRegionalRegularAverages
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.RelativeAverageKernelsTransports

@[expose] public section

/-! The straight-extension estimate for the two transport rules on the retained tori. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedAxialStraight

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice AxialRegular BoxGeometry
  AxialReference RetainedGauge RetainedCloseTransports RetainedInteriorStraddling
  RetainedRegionalRegularAverages

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- The axial-straight estimate on canonical averaged configurations, with
both orientations of a finer bond in the two endpoint blocks. -/
def RetainedAxialStraightAt (G : GaugeGroup N) (h : ℕ) (cs : ℝ) : Prop :=
  ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j ≤ k → ∀ (μ : Fin 4) (c : Fin 4 → ℤ)
    (U : Config N (nn h m k 0)) (t : TransportRule) (α : ℝ),
    let base := baseOf h m k c j
    let V := Mpow h m k (fun _ => True) loga U
    let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
    0 ≤ α → α ≤ cs →
    LocalGaugeField G (Reg h j μ 0 (base 0)) U →
    BlockHolonomies.PlaqBoundHS U (Reg h j μ 0 (base 0)) (α * K ^ j) →
    (∀ i < j, ∀ z, Lat (Lz h) (i + 1) z → InB (Lz h) j μ z → ∀ x : Pts h,
      blockTransport t (V i) (img h (base i) i z) h x = 1) →
    ∀ i < j, ∀ b : Bd (Lz h) j μ i, ∀ positive : Bool,
      let b₀ : Bond (nn h m k i) := ⟨img h (base i) i b.val.1, b.val.2, true⟩
      let s := sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i b
      ‖((V i).val (if positive then b₀ else b₀.rev) : Mat) -
        (if positive then s else s⁻¹ : GLN)‖ ≤
        max 1 (4 * (59 * Real.sqrt N)) * α

theorem region_iff {h j i : ℕ} {μ : Fin 4} {x : Fin 4 → ℤ}
    (hi : i ≤ j) (hx : Lat (Lz h) i x) :
    Rg h j μ i x ↔ InB (Lz h) j μ x := by
  have hW := two_Hw h j i
  have hD : 0 < Lz h ^ i := pow_pos (Lz_pos h) i
  have hDiv : Lz h ^ i ∣ Lz h ^ j := pow_dvd_pow _ hi
  have hPos : (1 : ℤ) ≤ Lz h ^ i := one_le_pow₀ (Lz_one h)
  rw [inB_iff (Lz_odd h) (Lz_one h)]
  constructor
  · intro H
    have side (ν : Fin 4) (hν : ν ≠ μ) :
        -(Lz h ^ j - 1) ≤ 2 * x ν ∧ 2 * x ν ≤ Lz h ^ j - 1 := by
      have hv := H ν
      change -Hw h j i ≤ x ν ∧ x ν ≤
        (if ν = μ ∨ ν = μ then Lz h ^ j else 0) + Hw h j i at hv
      simp only [hν, or_self, ↓reduceIte, zero_add] at hv
      omega
    have main := H μ
    change -Hw h j i ≤ x μ ∧ x μ ≤
      (if μ = μ ∨ μ = μ then Lz h ^ j else 0) + Hw h j i at main
    simp only [or_self, ↓reduceIte] at main
    exact ⟨side, by omega, by omega⟩
  · rintro ⟨hs, hμl, hμu⟩ ν
    have hx2 : Lz h ^ i ∣ 2 * x ν := dvd_mul_of_dvd_right (hx ν) _
    have hLow : -Lz h ^ j < 2 * x ν := by
      by_cases he : ν = μ
      · subst ν; omega
      · have := (hs ν he).1
        omega
    have hl := dvd_step hD hx2 (dvd_neg.2 hDiv) hLow
    change -Hw h j i ≤ x ν ∧ x ν ≤
      (if ν = μ ∨ ν = μ then Lz h ^ j else 0) + Hw h j i
    constructor
    · omega
    · by_cases he : ν = μ
      · subst ν
        have hUp : 2 * x μ < 3 * Lz h ^ j := by omega
        have HH := dvd_step hD (dvd_mul_of_dvd_right hDiv 3) hx2 hUp
        simp only [or_self, ↓reduceIte]
        omega
      · have hUp : 2 * x ν < Lz h ^ j := by have := (hs ν he).2; omega
        have HH := dvd_step hD hDiv hx2 hUp
        simp only [he, or_self, ↓reduceIte, zero_add]
        omega

theorem large_torus (h m k j : ℕ) (hm : 1 ≤ m) (hjk : j ≤ k) (hh : 1 ≤ h)
    {i : ℕ} (hi : i < j) : 3 * Lz h ^ (j - i) ≤ (nn h m k i : ℤ) := by
  have he : j - i + 1 ≤ m + (k - i) := by omega
  have hPow := Nat.pow_le_pow_right (show 0 < 2 * h + 1 by omega) he
  have hc : ((2 * h + 1 : ℕ) : ℤ) = Lz h := by simp [Lz]
  have h3 : (3 : ℤ) ≤ Lz h := by unfold Lz; omega
  have hPP : Lz h ^ (j - i + 1) ≤ Lz h ^ (m + (k - i)) := by
    rw [← hc]
    exact_mod_cast hPow
  have H := mul_le_mul_of_nonneg_left h3 (pow_nonneg (Lz_pos h).le (j - i))
  rw [pow_succ] at hPP
  simp only [nn, Nat.cast_mul, Nat.cast_pow, hc]
  calc
    3 * Lz h ^ (j - i) ≤ Lz h ^ (j - i) * Lz h := by
      rw [mul_comm (3 : ℤ)]
      exact H
    _ ≤ Lz h ^ (m + (k - i)) := hPP
    _ ≤ (2 : ℤ) * Lz h ^ (m + (k - i)) := by
      rw [two_mul]
      exact le_add_of_nonneg_right (pow_nonneg (Lz_pos h).le _)

private def orders (t : TransportRule) (p : Fin P4.length) : List (Fin 4) :=
  match t with
  | .axial => [0, 1, 2, 3]
  | .mean => fullOrd p

private theorem orders_perm (t : TransportRule) (p : Fin P4.length) :
    (orders t p).Perm [0, 1, 2, 3] := by
  cases t
  · exact List.Perm.refl _
  · exact fullOrd_perm p

private theorem orders_base (t : TransportRule) : orders t i0 = [0, 1, 2, 3] := by
  cases t
  · rfl
  · exact fullOrd_zero

private theorem fine_step_offset {n : ℕ} [NeZero n] {h : ℕ}
    (hn : 4 * h + 4 ≤ n) {y : Site n} {v : Fin 4 → ℤ} (hv : InM h v) (ν : Fin 4)
    (hx : ofs y v + unit n ν ∈ block y h) : InM h (v + Pi.single ν 1) := by
  obtain ⟨u, hu, he⟩ := hx
  change InM h u at hu
  have he' : ofs y (v + Pi.single ν 1) = ofs y u := (ofs1 y v ν).trans he
  have hc := ofs_inj hn y (a := v + Pi.single ν 1) (b := u)
    (fun κ => by
      have H := hv κ
      by_cases hκ : κ = ν
      · subst κ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
        omega)
    (fun κ => by have H := hu κ; omega) he'
  exact hc.symm ▸ hu

private theorem axial_path_of_point {n : ℕ} [NeZero n] (W : Config N n) (y : Site n)
    (h : ℕ) (p : Pts h) :
    blockTransport .axial W y h p =
      W.hol (stair y (offP h p) [0, 1, 2, 3] 0) := by
  change holG W y h p (suppOrd h p) = _
  rw [holG, stair_ordG, stair_filter y (offP h p) [0, 1, 2, 3]]
  rfl
-- Compare the local chart and canonical averages, then instantiate the two possible path families.
theorem retained_axial_straight [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) : ∃ cs : ℝ, 0 < cs ∧ RetainedAxialStraightAt G h cs := by
  classical
  obtain ⟨ε, hε, hReg⟩ := retained_regional_chart_agreement G hG h hh
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hG
  obtain ⟨c, hc, H⟩ := axial_regular G hG (NeZero.pos N) h hh
    (ι := Pts h) (P := fun p => Ords (offP h p))
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 0 < L := by positivity
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let cs := min ε (min c (ρ / (400 * Real.sqrt N * L ^ 2)))
  refine ⟨cs, lt_min hε (lt_min hc (by positivity)), ?_⟩
  intro m k j hm hj hjk μ c₀ U t α
  dsimp only
  intro hα hαc hU hP hAx i hi b positive
  let base := baseOf h m k c₀ j
  let R := Reg h j μ 0 (base 0)
  let U' := extend R U
  let V := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U'
  let K : ℝ := (L ^ 2)⁻¹
  have hU' : IsGField G U' := extend_isGField hU
  have hW := chartLevels_real hG h m k U' hU'
  have hαε : α ≤ ε := hαc.trans (min_le_left _ _)
  have hαC : α ≤ c := hαc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ 2 * h + 1 by omega)
  have hαClose : 2 * α ≤ ρ / (200 * Real.sqrt N * L ^ 2) := by
    have h := hαc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [show ρ / (200 * Real.sqrt N * L ^ 2) = 2 * (ρ / (400 * Real.sqrt N * L ^ 2)) by
      field_simp [hsN.ne', hL.ne'] <;> ring]
    linarith only [h]
  have hSize : ∀ l < j, 3 * Lz h ^ (j - l) ≤ (nn h m k l : ℤ) :=
    fun l hl => large_torus h m k j hm hjk hh hl
  have hDim : ∀ l < j, 4 * h + 4 ≤ nn h m k l := fun l hl => by
    have Hn := torus_ge hl (hSize l hl)
    omega
  have hShift (l : ℕ) (x : Fin 4 → ℤ) (hx : Lat (Lz h) l x) (ν : Fin 4) :
      img h (base l) l (x + Lz h ^ l • Pi.single ν 1) =
        img h (base l) l x + unit _ ν := (img_unit (base l) hx ν).symm
  have hR₀ (x : Fin 4 → ℤ) (hx : Lat (Lz h) 0 x) (hR : Rg h j μ 0 x) :
      img h (base 0) 0 x ∈ R :=
    ⟨x, hx, (region_iff (Nat.zero_le _) hx).1 hR, rfl⟩
  have hR₂ (x : Fin 4 → ℤ) (ν κ : Fin 4)
      (hx : Lat (Lz h) 0 x) (hR₀' : Rg h j μ 0 x)
      (hR₁ : Rg h j μ 0 (x + Pi.single ν 1))
      (hR₂' : Rg h j μ 0 (x + Pi.single κ 1))
      (hR₃ : Rg h j μ 0 (x + Pi.single ν 1 + Pi.single κ 1)) :
      PlaqIn R ν κ (img h (base 0) 0 x) := by
    have hStep (w : Fin 4 → ℤ) (d : Fin 4) :
        img h (base 0) 0 (w + Pi.single d 1) = img h (base 0) 0 w + unit _ d := by
      simpa only [pow_zero, one_smul] using hShift 0 w (lat_zero' w) d
    refine ⟨hR₀ x hx hR₀', ?_, ?_, ?_⟩
    · rw [← hStep]; exact hR₀ _ (lat_zero' _) hR₁
    · rw [← hStep]; exact hR₀ _ (lat_zero' _) hR₂'
    · rw [← hStep x ν, ← hStep]; exact hR₀ _ (lat_zero' _) hR₃
  have hP' : BlockHolonomies.PlaqBoundHS U' R (α * K ^ j) := by
    intro ν κ x hx
    rw [extend_plaq U hx]
    exact hP ν κ x hx
  have hFine (ν : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) 0 x)
      (r₀ : Rg h j μ 0 x) (r₁ : Rg h j μ 0 (x + Pi.single ν 1)) :
      U ν (img h (base 0) 0 x) = U' ν (img h (base 0) 0 x) := by
    have hs : img h (base 0) 0 x + unit _ ν ∈ R := by
      rw [← hShift 0 x hx ν]
      exact hR₀ _ (lat_zero' _) (by simpa only [pow_zero, one_smul] using r₁)
    exact (extend_val U ⟨img h (base 0) 0 x, ν, true⟩ (hR₀ x hx r₀) hs).symm
  obtain ⟨hAgree, hChartP⟩ := hReg m k j μ hjk hDim c₀ U U' α hU' hα hαε hFine
    (fun ν κ x hx r₀ r₁ r₂ r₃ => hP' ν κ _ (hR₂ x ν κ hx r₀ r₁ r₂ r₃))
  change (∀ l ≤ j, ∀ ν x, Lat (Lz h) l x → Rg h j μ l x →
    Rg h j μ l (x + Lz h ^ l • Pi.single ν 1) →
    V l ν (img h (base l) l x) = W l ν (img h (base l) l x)) at hAgree
  change (∀ l ≤ j, ∀ ν κ x, Lat (Lz h) l x → Rg h j μ l x →
    Rg h j μ l (x + Lz h ^ l • Pi.single ν 1) →
    Rg h j μ l (x + Lz h ^ l • Pi.single κ 1) →
    hs (((plaq (W l) ν κ (img h (base l) l x) : GLN) : Mat) - 1) ≤
      2 * α * K ^ (j - l)) at hChartP
  have hChild (l : ℕ) (hl : l < j) (z : Fin 4 → ℤ) (hz : Lat (Lz h) (l + 1) z)
      (hzB : InB (Lz h) j μ z) (v : Fin 4 → ℤ) (hv : InM h v) :
      Lat (Lz h) l (z + Lz h ^ l • v) ∧ Rg h j μ l (z + Lz h ^ l • v) ∧
        img h (base l) l (z + Lz h ^ l • v) = ofs (img h (base l) l z) v := by
    refine ⟨lat_add_smul (CoreLean.AxialStraightLattice.lat_le hz) v, ?_, (img_add (base l) (CoreLean.AxialStraightLattice.lat_le hz) v).symm⟩
    obtain ⟨p, hp⟩ := offP_surj h hv
    rw [← hp]
    exact rg_site ((region_iff (Nat.succ_le_of_lt hl) hz).2 hzB) p
  have blockTransport_extend (s : TransportRule) {n : ℕ} [NeZero n] (F : Config N n)
      (y : Site n) (p : Pts h) :
      blockTransport s (extend (block y h) F) y h p = blockTransport s F y h p := by
    cases s
    · exact extend_holG_of_subset F y h p _ (Set.Subset.rfl)
    · exact extend_trans_of_subset F y h p (Set.Subset.rfl)
  have hAxW (l : ℕ) (hl : l < j) (z : Fin 4 → ℤ)
      (hz : Lat (Lz h) (l + 1) z) (hzB : InB (Lz h) j μ z) (p : Pts h) :
      blockTransport t (W l) (img h (base l) l z) h p = 1 := by
    let y := img h (base l) l z
    let B := block y h
    have hExt : extend B (V l) = extend B (W l) := by
      funext d x
      unfold extend
      split_ifs with hx
      · obtain ⟨v, hv, rfl⟩ := hx.1
        have hv' := fine_step_offset (hDim l hl) hv d hx.2
        obtain ⟨hLat, hR, he⟩ := hChild l hl z hz hzB v hv
        obtain ⟨_, hR', _⟩ := hChild l hl z hz hzB (v + Pi.single d 1) hv'
        have h := hAgree l hl.le d (z + Lz h ^ l • v) hLat hR (by
          rw [add_assoc, ← smul_add]
          exact hR')
        rwa [he] at h
      · rfl
    calc
      blockTransport t (W l) y h p = blockTransport t (extend B (W l)) y h p :=
        (blockTransport_extend t (W l) y p).symm
      _ = blockTransport t (extend B (V l)) y h p := by rw [hExt]
      _ = blockTransport t (V l) y h p := blockTransport_extend t (V l) y p
      _ = 1 := hAx l hl z hz hzB p
  have hBlockP (l : ℕ) (hl : l < j) (z : Fin 4 → ℤ)
      (hz : Lat (Lz h) (l + 1) z) (hzB : InB (Lz h) j μ z) :
      BlockHolonomies.PlaqBoundHS (W l) (block (img h (base l) l z) h)
        (ρ / (200 * Real.sqrt N * L ^ 2)) := by
    intro ν κ x hx
    obtain ⟨v, hv, rfl⟩ := hx.1
    have hv₁ := fine_step_offset (hDim l hl) hv ν hx.2.1
    have hv₂ := fine_step_offset (hDim l hl) hv κ hx.2.2.1
    obtain ⟨hLat, hR, he⟩ := hChild l hl z hz hzB v hv
    obtain ⟨_, h₁, _⟩ := hChild l hl z hz hzB _ hv₁
    obtain ⟨_, h₂, _⟩ := hChild l hl z hz hzB _ hv₂
    have H := hChartP l hl.le ν κ (z + Lz h ^ l • v) hLat hR
      (by rw [add_assoc, ← smul_add]; exact h₁)
      (by rw [add_assoc, ← smul_add]; exact h₂)
    rw [he] at H
    exact H.trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity : 0 ≤ K)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)))).trans hαClose)
  have hNormalized (l : ℕ) (hl : l < j) (z : Fin 4 → ℤ)
      (hz : Lat (Lz h) (l + 1) z) (hzB : InB (Lz h) j μ z)
      (v : Fin 4 → ℤ) (hv : InM h v) :
      IsMeanOf (fun γ => (W l).hol (stair (img h (base l) l z) v (orders t γ) 0)) i0 1 := by
    obtain ⟨p, hp⟩ := offP_surj h hv
    have hTx := hAxW l hl z hz hzB p
    let y := img h (base l) l z
    cases t with
    | axial =>
      have hHol : (W l).hol (stair y v [0, 1, 2, 3] 0) = 1 := by
        rw [axial_path_of_point, hp] at hTx
        exact hTx
      change IsMeanOf (fun _ : Fin P4.length => (W l).hol (stair y v [0, 1, 2, 3] 0)) i0 1
      rw [hHol]
      exact isMeanOf_one i0
    | mean =>
      have hD : MeanDefined (W l) y h p :=
        ((hClose ρ hρ le_rfl) (W l) (W l) y h 0 hh
          (fun b _ _ => ⟨(hW l).val_mem b, (hW l).val_mem b⟩)
          (hBlockP l hl z hz hzB) (fun b _ _ => by simp) (by positivity) p).1
      have hFull := (isMeanOf_full_iff_G (W l) y h p _).2 hD
      change trans (W l) y h p = 1 at hTx
      rw [hTx, hp] at hFull
      exact hFull
  have hChartAvg (l : ℕ) (hl : l < j) (ct : Bd (Lz h) j μ (l + 1)) :
      (W (l + 1)).val ⟨img h (base (l + 1)) (l + 1) ct.val.1, ct.val.2, true⟩ =
        avgB G (W l) (img h (base l) l ct.val.1) ct.val.2 (2 * h + 1) (offP h) (ordG h) := by
    change avgB G (W l) (up h m k l (img h (base (l + 1)) (l + 1) ct.val.1))
      ct.val.2 (2 * h + 1) (offP h) (ordG h) = _
    rw [up_img h m k base l (hl.trans_le hjk) (base_up h m k c₀ j l hl (hl.trans_le hjk))
      ct.val.1 ct.property.1]
  have Hbound := H j hj μ (nn h m k) hSize base W (fun l _ => hW l) α hα hαC
    hP' (offP h) (ordG h) (by simp [Pts]) (fun p => card_ords_pos _)
    (ordG_perm h) (offP_inM h) (by rw [P4_length]; norm_num)
    (orders t) (orders_perm t) i0 (orders_base t) hNormalized hChartAvg i hi.le b
  let b₀ : Bond (nn h m k i) := ⟨img h (base i) i b.val.1, b.val.2, true⟩
  let s := sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i b
  have hB₀ : (V i).val b₀ = (W i).val b₀ := by
    apply hAgree i hi.le b.val.2 b.val.1 b.property.1
      ((region_iff hi.le b.property.1).2 b.property.2.1)
    rw [← ev_eq_smul]
    exact (region_iff hi.le (lat_add (Lz_odd h) (Lz_one h) b.property.1
      (ev_lat (Lz_odd h) (Lz_one h) i b.val.2))).2 b.property.2.2
  let ct := cbond (Lz h) (Lz_odd h) (Lz_one h) j μ hj
  have hTopEq : V j μ (base j) = W j μ (base j) := by
    have hZero : img h (base j) j 0 = base j := by
      have hz : qt h j 0 = 0 := by funext ν; simp [qt]
      rw [img, hz, ofs_zero]
    rw [← hZero]
    apply hAgree j le_rfl μ 0 ct.property.1 ((region_iff le_rfl ct.property.1).2 ct.property.2.1)
    rw [← ev_eq_smul]
    exact (region_iff le_rfl (lat_add (Lz_odd h) (Lz_one h) ct.property.1
      (ev_lat (Lz_odd h) (Lz_one h) j μ))).2 ct.property.2.2
  have hZero : img h (base j) j 0 = base j := by
    have hz : qt h j 0 = 0 := by funext ν; simp [qt]
    rw [img, hz, ofs_zero]
  have hTarget : (s : Mat) = sval (Lz h) j μ (1 : Mat)
      (((W j).val ⟨img h (base j) j 0, μ, true⟩ : GLN) : Mat) i b := by
    change (s : Mat) = sval (Lz h) j μ (1 : Mat) (W j μ (img h (base j) j 0)) i b
    unfold s sval
    rw [hTopEq, hZero]
    split_ifs <;> simp
  have hPos : ‖(((V i).val b₀ : GLN) : Mat) - (s : Mat)‖ ≤
      max 1 (4 * (59 * Real.sqrt N)) * α := by
    rw [hB₀, hTarget]
    exact Hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hα)
  cases positive with
  | true => exact hPos
  | false =>
    have hu : IsU ((V i).val b₀) := by rw [hB₀]; exact val_isU (hW i).gauge b₀
    have hs : IsU s := by
      unfold s sval
      rw [hTopEq]
      split_ifs
      · exact IsU.one
      · exact (hW j).gauge μ (base j)
    change ‖((((V i).val b₀.rev : GLN)) : Mat) - ((s⁻¹ : GLN) : Mat)‖ ≤ _
    rw [Config.val_rev]
    let g := (V i).val b₀
    have e : g⁻¹ * (s⁻¹)⁻¹ = g⁻¹ * ((g * s⁻¹)⁻¹) * (g⁻¹)⁻¹ := by
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [← norm_mul_inv_sub_one'' (g := g⁻¹) hs.inv, e,
      norm_conj_sub_one' hu.inv, norm_inv_sub_one' (hu.mul hs.inv), norm_mul_inv_sub_one'' hs]
    exact hPos


private theorem decode_positive_bond {n : ℕ} [NeZero n] {h j i : ℕ} (hi : i < j)
    (hn : 3 * Lz h ^ (j - i) ≤ (n : ℤ)) (y : Site n) (μ ν : Fin 4)
    {x : Site n} (hx : x ∈ Reg h j μ i y) (hx' : x + unit n ν ∈ Reg h j μ i y) :
    ∃ a : Bd (Lz h) j μ i, a.val.2 = ν ∧ x = img h y i a.val.1 := by
  obtain ⟨v, hv, hvB, rfl⟩ := hx
  obtain ⟨w, hw, hwB, hEq⟩ := hx'
  have hLat : Lat (Lz h) i (v + Lz h ^ i • Pi.single ν 1) := lat_add_smul hv _
  have hImg : img h y i (v + Lz h ^ i • Pi.single ν 1) = img h y i w :=
    (img_unit y hv ν).symm.trans hEq
  have hPow : Lz h ^ i ≤ Lz h ^ j := pow_le_pow_right₀ (Lz_one h) hi.le
  have hEq' : v + Lz h ^ i • Pi.single ν 1 = w := by
    apply decode_pt hi.le hn y hLat hw hImg
    intro κ
    have h1 := inB_bound hvB κ
    have h2 := inB_bound hwB κ
    have hPow₀ : 0 ≤ Lz h ^ i := pow_nonneg (Lz_pos h).le _
    rw [abs_lt]
    by_cases he : κ = ν
    · subst κ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne he, mul_zero, add_zero]
      omega
  refine ⟨⟨(v, ν), hv, hvB, ?_⟩, rfl, rfl⟩
  change InB (Lz h) j μ (v + ev (Lz h) i ν)
  rwa [ev_eq_smul, hEq']

/-- Every oriented bond of the two endpoint blocks is represented by a
positive bond in the integer box, possibly reversed. -/
theorem reg_bond_coordinates {n : ℕ} [NeZero n] {h j i : ℕ} (hi : i < j)
    (hn : 3 * Lz h ^ (j - i) ≤ (n : ℤ)) (y : Site n) (μ : Fin 4) (b : Bond n)
    (hb : b.site ∈ Reg h j μ i y) (hb' : b.plus ∈ Reg h j μ i y) :
    ∃ a : Bd (Lz h) j μ i,
      let baseBond : Bond n := ⟨img h y i a.val.1, a.val.2, true⟩
      b = if b.pos then baseBond else baseBond.rev := by
  rcases b with ⟨x, ν, p⟩
  cases p
  · let b : Bond n := ⟨x, ν, false⟩
    have hplus : b.rev.site + unit _ ν ∈ Reg h j μ i y := by
      change x - unit _ ν + unit _ ν ∈ Reg h j μ i y
      simpa only [sub_add_cancel] using hb
    obtain ⟨a, hν, hEq⟩ := decode_positive_bond hi hn y μ ν (x := b.rev.site) hb' hplus
    refine ⟨a, ?_⟩
    have he : b.rev = (⟨img h y i a.val.1, a.val.2, true⟩ : Bond n) := by
      change ({site := b.rev.site, dir := ν, pos := true} : Bond n) = _
      exact congrArg₂ (fun x d => (⟨x, d, true⟩ : Bond n)) hEq hν.symm
    change b = (⟨img h y i a.val.1, a.val.2, true⟩ : Bond n).rev
    rw [← he]
    simp [b, Bond.rev, Bond.plus]
  · obtain ⟨a, hν, hEq⟩ := decode_positive_bond hi hn y μ ν hb hb'
    refine ⟨a, ?_⟩
    change ({site := x, dir := ν, pos := true} : Bond n) =
      ⟨img h y i a.val.1, a.val.2, true⟩
    exact congrArg₂ (fun x d => (⟨x, d, true⟩ : Bond n)) hEq hν.symm

/-- The axial-straight estimate on every oriented bond of the actual
torus region. The witness specifies the canonical straight value. -/
def RetainedAxialStraightBondsAt (G : GaugeGroup N) (h : ℕ) (cs : ℝ) : Prop :=
  ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j ≤ k → ∀ (μ : Fin 4) (c : Fin 4 → ℤ)
    (U : Config N (nn h m k 0)) (t : TransportRule) (α : ℝ),
    let base := baseOf h m k c j
    let V := Mpow h m k (fun _ => True) loga U
    let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
    0 ≤ α → α ≤ cs →
    LocalGaugeField G (Reg h j μ 0 (base 0)) U →
    BlockHolonomies.PlaqBoundHS U (Reg h j μ 0 (base 0)) (α * K ^ j) →
    (∀ i < j, ∀ z, Lat (Lz h) (i + 1) z → InB (Lz h) j μ z → ∀ x : Pts h,
      blockTransport t (V i) (img h (base i) i z) h x = 1) →
    ∀ i < j, ∀ b : Bond (nn h m k i), b.site ∈ Reg h j μ i (base i) →
      b.plus ∈ Reg h j μ i (base i) →
      ∃ a : Bd (Lz h) j μ i,
        let b₀ : Bond (nn h m k i) := ⟨img h (base i) i a.val.1, a.val.2, true⟩
        let s := sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i a
        (b = if b.pos then b₀ else b₀.rev) ∧
          ‖((V i).val b : Mat) - (if b.pos then s else s⁻¹ : GLN)‖ ≤
            max 1 (4 * (59 * Real.sqrt N)) * α

/-- The axial-straight corollary for all the bonds of the two endpoint
blocks, with either transport rule and the manuscript constant. -/
theorem retained_axial_straight_all_bonds [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs : ℝ, 0 < cs ∧ RetainedAxialStraightBondsAt G h cs := by
  obtain ⟨cs, hcs, H⟩ := retained_axial_straight G hG h hh
  refine ⟨cs, hcs, ?_⟩
  intro m k j hm hj hjk μ c U t α
  dsimp only
  intro hα hαc hU hP hAx i hi b hb hb'
  let base := baseOf h m k c j
  obtain ⟨a, he⟩ := reg_bond_coordinates hi (large_torus h m k j hm hjk hh hi)
    (base i) μ b hb hb'
  refine ⟨a, he, ?_⟩
  let V := Mpow h m k (fun _ => True) loga U
  let b₀ : Bond (nn h m k i) := ⟨img h (base i) i a.val.1, a.val.2, true⟩
  have hv : (V i).val b = (V i).val (if b.pos then b₀ else b₀.rev) :=
    congrArg ((V i).val) he
  change ‖((V i).val b : Mat) -
    ((if b.pos then sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i a
      else (sval (Lz h) j μ (1 : GLN) (V j μ (base j)) i a)⁻¹) : GLN)‖ ≤ _
  rw [hv]
  exact H m k j hm hj hjk μ c U t α hα hαc hU hP hAx i hi a b.pos

end CoreLean.RetainedAxialStraight
