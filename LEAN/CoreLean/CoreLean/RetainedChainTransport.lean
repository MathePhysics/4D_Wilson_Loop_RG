import CoreLean.RetainedAxialStraight
import CoreLean.RetainedInteriorParentChain
import CoreLean.StraightExtension

/-! Straight extensions and transports along block chains on the retained tori. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedChainTransport

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice AxialReference AxialRegular BoxGeometry
  RetainedGauge RetainedRegionalRegularAverages RetainedAxialStraight StraightExtension
  Contracted.Grid

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

private def spanHalf (h i j : ℕ) : ℕ := Blocks.half (2 * h + 1) (j - i)

private theorem span_size (h i j : ℕ) : 2 * spanHalf h i j + 1 = (2 * h + 1) ^ (j - i) :=
  Blocks.two_half_add_one ⟨h, by omega⟩ (j - i)

/-- The coarse centre of a site, using centred integer division by the
ratio of the two spacings. -/
def coarseCentre (h m k i j : ℕ) (x : Site (nn h m k i)) : Site (nn h m k j) :=
  fun ν => (Kz (spanHalf h i j) (x ν).val : ZMod (nn h m k j))

/-- The straight extension of a coarse field to a finer lattice. A bond
inside one block is trivial, and a crossing reads the outgoing coarse value. -/
def straightExtension (h m k j : ℕ) (V : Config N (nn h m k j)) (i : ℕ) :
    Config N (nn h m k i) :=
  fun ν x =>
    if coarseCentre h m k i j x = coarseCentre h m k i j (x + unit _ ν) then
      1
    else V ν (coarseCentre h m k i j x)

/-- Clause (iii) on actual oriented bonds joined to the coarse scale.
The pair of neighbouring blocks is specified by its first centre and direction. -/
def StraightExtensionAveragesAt (G : GaugeGroup N) (h : ℕ) : Prop :=
  ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j ≤ k → ∀ (μ : Fin 4) (c : Fin 4 → ℤ)
    (V : Config N (nn h m k j)), IsGField G V →
    let base := baseOf h m k c j
    let U := straightExtension h m k j V 0
    ∀ i < j, ∀ b : Bond (nn h m k i), b.site ∈ Reg h j μ i (base i) →
      b.plus ∈ Reg h j μ i (base i) →
      (Mpow h m k (fun _ => True) loga U i).val b = (straightExtension h m k j V i).val b

private theorem centre_from_lift {h m k i j : ℕ} (hi : i ≤ j) (hj : j ≤ k)
    (x : Site (nn h m k i)) (ν : Fin 4) (v : ℤ)
    (hv : (v : ZMod (nn h m k i)) = x ν) :
    coarseCentre h m k i j x ν = (Kz (spanHalf h i j) v : ZMod (nn h m k j)) := by
  let n := nn h m k i
  let n' := nn h m k j
  have hval : (((x ν).val : ℤ) : ZMod n) = x ν := by simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 (hv.trans hval.symm)
  have en : n = (2 * spanHalf h i j + 1) * n' := by
    dsimp only [n, n']
    have hsum : m + (k - i) = (j - i) + (m + (k - j)) := by omega
    rw [nn, nn, span_size, hsum, pow_add]
    ring
  have e : ((x ν).val : ℤ) = v + ((2 * spanHalf h i j + 1 : ℕ) : ℤ) * (n' * q) := by
    rw [en] at hq
    push_cast at hq ⊢
    linarith only [hq]
  simp only [coarseCentre]
  rw [e, Kz_add_mul]
  push_cast
  simp [n']

private theorem centre_of_block_image {h m k i j : ℕ} (hi : i ≤ j) (hj : j ≤ k)
    (c s x : Fin 4 → ℤ) (hx : Lat (Lz h) i x) (hb : Blk (Lz h) j (Lz h ^ j • s) x) :
    coarseCentre h m k i j (img h (baseOf h m k c j i) i x) =
      fun ν => ((c ν + s ν : ℤ) : ZMod (nn h m k j)) := by
  let H := spanHalf h i j
  let Q : ℤ := ((2 * H + 1 : ℕ) : ℤ)
  let A := Lz h ^ i
  have hQ : Q = Lz h ^ (j - i) := by
    change ((2 * spanHalf h i j + 1 : ℕ) : ℤ) = _
    rw [span_size]
    simp [Lz]
  have hAQ : Lz h ^ j = A * Q := by
    dsimp only [A]
    rw [hQ, ← pow_add, Nat.add_sub_cancel' hi]
  have hA : 0 < A := pow_pos (Lz_pos h) _
  funext ν
  have hu : ((Q * c ν + qt h i x ν : ℤ) : ZMod (nn h m k i)) =
      img h (baseOf h m k c j i) i x ν := by
    simp [img, ofs, baseOf, hQ]
  rw [centre_from_lift hi hj _ ν _ hu]
  let d := qt h i x ν - Q * s ν
  have hxd : x ν - (Lz h ^ j • s) ν = A * d := by
    have he := congrFun (qt_spec hx) ν
    simp only [Pi.smul_apply, smul_eq_mul] at he
    rw [Pi.smul_apply, smul_eq_mul, he, hAQ]
    dsimp only [A, d]
    ring
  have hd := hb ν
  change -(Lz h ^ j - 1) ≤ 2 * (x ν - (Lz h ^ j • s) ν) ∧
    2 * (x ν - (Lz h ^ j • s) ν) ≤ Lz h ^ j - 1 at hd
  rw [hxd, hAQ] at hd
  have hLower : -Q < 2 * d := by
    apply lt_of_mul_lt_mul_left (a := A) _ hA.le
    rw [mul_neg]
    linarith only [hd.1]
  have hUpper : 2 * d < Q := by
    apply lt_of_mul_lt_mul_left (a := A) _ hA.le
    linarith only [hd.2]
  have hQ' : Q = 2 * (H : ℤ) + 1 := by dsimp only [Q]; push_cast; rfl
  have hD : Kz H d = 0 := by
    unfold Kz
    exact Int.ediv_eq_zero_of_lt (by omega) (by change d + (H : ℤ) < Q; omega)
  have e : Q * c ν + qt h i x ν = d + Q * (c ν + s ν) := by
    dsimp only [d]
    ring
  rw [e, Kz_add_mul, hD, zero_add]

private theorem centre_left {h m k i j : ℕ} (hi : i ≤ j) (hj : j ≤ k)
    (c x : Fin 4 → ℤ) (hx : Lat (Lz h) i x) (hb : Blk (Lz h) j 0 x) :
    coarseCentre h m k i j (img h (baseOf h m k c j i) i x) =
      baseOf h m k c j j := by
  have H := centre_of_block_image (m := m) hi hj c 0 x hx (by simpa only [smul_zero] using hb)
  rw [H]
  funext ν
  simp [baseOf]

private theorem centre_right {h m k i j : ℕ} (hi : i ≤ j) (hj : j ≤ k)
    (μ : Fin 4) (c x : Fin 4 → ℤ) (hx : Lat (Lz h) i x) (hb : Blk (Lz h) j (cp (Lz h) j μ) x) :
    coarseCentre h m k i j (img h (baseOf h m k c j i) i x) =
      baseOf h m k c j j + unit _ μ := by
  have H := centre_of_block_image (m := m) hi hj c (Pi.single μ 1) x hx (by
    rw [← ev_eq_smul]
    exact hb)
  rw [H]
  funext ν
  by_cases hν : ν = μ <;> simp [baseOf, unit, hν]

private theorem centres_differ (h m k j : ℕ) (y : Site (nn h m k j)) (μ : Fin 4) :
    y ≠ y + unit _ μ := by
  intro he
  have heμ := congrFun he μ
  simp only [Pi.add_apply, unit, Pi.single_eq_same] at heμ
  have h1 : (1 : ZMod (nn h m k j)) = 0 := by
    apply add_left_cancel (a := y μ)
    simpa only [add_zero] using heμ.symm
  have hn : nn h m k j = 1 := ZMod.one_eq_zero_iff.1 h1
  unfold nn at hn
  omega

private def straightPotential (h m k j i : ℕ) (c : Fin 4 → ℤ) (W : GLN)
    (x : Site (nn h m k i)) : GLN :=
  if coarseCentre h m k i j x = baseOf h m k c j j then 1 else W⁻¹

set_option maxHeartbeats 800000 in
-- The four side memberships identify the local restrictions of the straight field.
private theorem straight_on_box_positive {h m k j i : ℕ} (hi : i ≤ j) (hj : j ≤ k)
    (c : Fin 4 → ℤ) (μ : Fin 4) (V : Config N (nn h m k j)) (b : Bd (Lz h) j μ i) :
    let y := baseOf h m k c j j
    let x := img h (baseOf h m k c j i) i b.val.1
    let W := V μ y
    (straightExtension h m k j V i).val ⟨x, b.val.2, true⟩ =
        sval (Lz h) j μ (1 : GLN) W i b ∧
      straightExtension h m k j V i b.val.2 x =
        straightPotential h m k j i c W x *
          (straightPotential h m k j i c W (x + unit _ b.val.2))⁻¹ := by
  dsimp only
  let y := baseOf h m k c j j
  let v := b.val.1
  let ν := b.val.2
  let v' := v + ev (Lz h) i ν
  let x := img h (baseOf h m k c j i) i v
  let W := V μ y
  have hLat : Lat (Lz h) i v := b.property.1
  have hLat' : Lat (Lz h) i v' :=
    lat_add (Lz_odd h) (Lz_one h) hLat (ev_lat (Lz_odd h) (Lz_one h) i ν)
  have hImg : img h (baseOf h m k c j i) i v' = x + unit _ ν := by
    dsimp only [v']
    rw [ev_eq_smul]
    exact (img_unit _ hLat ν).symm
  have hNe := centres_differ h m k j y μ
  have hBox : InB (Lz h) j μ v := b.property.2.1
  have hBox' : InB (Lz h) j μ v' := b.property.2.2
  change straightExtension h m k j V i ν x = _ ∧
    straightExtension h m k j V i ν x =
      straightPotential h m k j i c W x * (straightPotential h m k j i c W (x + unit _ ν))⁻¹
  rcases hBox with hv | hv <;> rcases hBox' with hv' | hv'
  · have hz : coarseCentre h m k i j x = y := centre_left (m := m) hi hj c v hLat hv
    have hz' := centre_left (m := m) hi hj c v' hLat' hv'
    rw [hImg] at hz'
    change coarseCentre h m k i j (x + unit _ ν) = y at hz'
    simp [straightExtension, straightPotential, hz, hz', sval, side,
      show Blk (Lz h) j 0 b.val.1 from hv, show Blk (Lz h) j 0 (b.val.1 + ev (Lz h) i b.val.2) from hv']
  · have hν : ν = μ := by
      by_contra hn
      have hl := (hv μ).2
      have hr := (hv' μ).1
      simp only [Pi.zero_apply, sub_zero] at hl
      change -(Lz h ^ j - 1) ≤ 2 * ((v + ev (Lz h) i ν) μ - cp (Lz h) j μ μ) at hr
      simp only [Pi.add_apply, cp, ev, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn),
        add_zero] at hr
      omega
    have hz : coarseCentre h m k i j x = y := centre_left (m := m) hi hj c v hLat hv
    have hz' := centre_right (m := m) hi hj μ c v' hLat' hv'
    rw [hImg] at hz'
    change coarseCentre h m k i j (x + unit _ ν) = y + unit _ μ at hz'
    rw [hν] at hz'
    have hNot : ¬ Blk (Lz h) j 0 v' := fun x => excl (Lz_odd h) (Lz_one h) x hv'
    simp [straightExtension, straightPotential, hz, hz', hν, hNe, Ne.symm hNe, sval, side,
      show Blk (Lz h) j 0 b.val.1 from hv,
      show ¬ Blk (Lz h) j 0 (b.val.1 + ev (Lz h) i b.val.2) from hNot, W, y]
  · exfalso
    have hl := (hv' μ).2
    have hr := (hv μ).1
    have hs : 0 ≤ ev (Lz h) i ν μ := by
      by_cases hμν : μ = ν
      · simp [ev, hμν, (Lz_pos h).le]
      · simp [ev, Pi.single_eq_of_ne hμν]
    change 2 * ((v + ev (Lz h) i ν) μ - 0) ≤ Lz h ^ j - 1 at hl
    simp only [Pi.add_apply, sub_zero] at hl
    simp only [cp, ev, Pi.single_eq_same] at hr
    omega
  · have hz : coarseCentre h m k i j x = y + unit _ μ :=
      centre_right (m := m) hi hj μ c v hLat hv
    have hz' := centre_right (m := m) hi hj μ c v' hLat' hv'
    rw [hImg] at hz'
    change coarseCentre h m k i j (x + unit _ ν) = y + unit _ μ at hz'
    have hn : ¬ Blk (Lz h) j 0 v := fun x => excl (Lz_odd h) (Lz_one h) x hv
    have hn' : ¬ Blk (Lz h) j 0 v' := fun x => excl (Lz_odd h) (Lz_one h) x hv'
    simp [straightExtension, straightPotential, hz, hz', sval, side,
      show ¬ Blk (Lz h) j 0 b.val.1 from hn,
      show ¬ Blk (Lz h) j 0 (b.val.1 + ev (Lz h) i b.val.2) from hn']

private theorem straight_flat {h m k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hSize : 3 * Lz h ^ (j - 0) ≤ (nn h m k 0 : ℤ))
    (c : Fin 4 → ℤ) (μ : Fin 4) (V : Config N (nn h m k j)) :
    BlockHolonomies.PlaqBoundHS (straightExtension h m k j V 0)
      (Reg h j μ 0 (baseOf h m k c j 0)) 0 := by
  let base := baseOf h m k c j
  let R := Reg h j μ 0 (base 0)
  let U := straightExtension h m k j V 0
  let F := straightPotential h m k j 0 c (V μ (base j))
  have hVal (ν : Fin 4) (x : Site (nn h m k 0)) (hx : x ∈ R) (hx' : x + unit _ ν ∈ R) :
      U ν x = F x * (F (x + unit _ ν))⁻¹ := by
    let b : Bond (nn h m k 0) := ⟨x, ν, true⟩
    obtain ⟨d, hd⟩ := reg_bond_coordinates hj hSize (base 0) μ b hx hx'
    have he : b = ⟨img h (base 0) 0 d.val.1, d.val.2, true⟩ := hd
    have hxEq := congrArg Bond.site he
    have hvEq := congrArg Bond.dir he
    change x = img h (base 0) 0 d.val.1 at hxEq
    change ν = d.val.2 at hvEq
    rw [hxEq, hvEq]
    exact (straight_on_box_positive (i := 0) (Nat.zero_le j) hjk c μ V d).2
  intro ν κ x hx
  have hFinal : x + unit _ κ + unit _ ν ∈ R := by
    rw [add_right_comm]
    exact hx.2.2.2
  have hP : plaq U ν κ x = 1 := by
    rw [plaq_eq, hVal ν x hx.1 hx.2.1, hVal κ (x + unit _ ν) hx.2.1 hx.2.2.2,
      hVal ν (x + unit _ κ) hx.2.2.1 hFinal, hVal κ x hx.1 hx.2.2.1,
      show x + unit _ κ + unit _ ν = x + unit _ ν + unit _ κ by abel]
    group
  change hs (((plaq U ν κ x : GLN) : Mat) - 1) ≤ 0
  rw [hP, Units.val_one, sub_self, hs_zero']

set_option maxHeartbeats 1450000 in
-- Compare the canonical averages with the chart recurrence on the flat two-block region.
/-- The canonical averages of the straight extension are the straight
extension at each intermediate scale. -/
theorem retained_straight_extension_averages [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) : StraightExtensionAveragesAt G h := by
  obtain ⟨ε, hε, hReg⟩ := retained_regional_chart_agreement G hG h hh
  intro m k j hm hj hjk μ c V hV
  dsimp only
  intro i hi b hb hb'
  let base := baseOf h m k c j
  let U := straightExtension h m k j V 0
  let A := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U
  have hSize : ∀ l < j, 3 * Lz h ^ (j - l) ≤ (nn h m k l : ℤ) :=
    fun l hl => large_torus h m k j hm hjk hh hl
  have hDim : ∀ l < j, 4 * h + 4 ≤ nn h m k l := fun l hl => by
    have Hn := torus_ge hl (hSize l hl)
    omega
  have hU : IsGField G U := by
    intro ν x
    unfold U straightExtension
    split_ifs
    · exact G.carrier.one_mem
    · exact hV ν _
  have hP := straight_flat hj hjk (hSize 0 hj) c μ V
  have hFine (ν κ : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) 0 x)
      (r₀ : Rg h j μ 0 x) (r₁ : Rg h j μ 0 (x + Pi.single ν 1))
      (r₂ : Rg h j μ 0 (x + Pi.single κ 1))
      (r₃ : Rg h j μ 0 (x + Pi.single ν 1 + Pi.single κ 1)) :
      hs (((plaq U ν κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤
        0 * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j := by
    have hR (w : Fin 4 → ℤ) (hw : Rg h j μ 0 w) : img h (base 0) 0 w ∈ Reg h j μ 0 (base 0) :=
      ⟨w, lat_zero' w, (region_iff (Nat.zero_le _) (lat_zero' w)).1 hw, rfl⟩
    have hShift (w : Fin 4 → ℤ) (d : Fin 4) :
        img h (base 0) 0 (w + Pi.single d 1) = img h (base 0) 0 w + unit _ d := by
      simpa only [pow_zero, one_smul] using (img_unit (base 0) (lat_zero' w) d).symm
    rw [zero_mul]
    apply hP
    refine ⟨hR x r₀, ?_, ?_, ?_⟩
    · rw [← hShift]; exact hR _ r₁
    · rw [← hShift]; exact hR _ r₂
    · rw [← hShift x ν, ← hShift]; exact hR _ r₃
  obtain ⟨hAgree, _⟩ := hReg m k j μ hjk hDim c U U 0 hU le_rfl hε.le
    (fun _ _ _ _ _ => rfl) hFine
  change (∀ l ≤ j, ∀ ν x, Lat (Lz h) l x → Rg h j μ l x →
    Rg h j μ l (x + Lz h ^ l • Pi.single ν 1) →
    A l ν (img h (base l) l x) = W l ν (img h (base l) l x)) at hAgree
  have hChartRel (l : ℕ) (hl : l < j) (d : Bd (Lz h) j μ (l + 1)) :
      (W (l + 1)).val ⟨img h (base (l + 1)) (l + 1) d.val.1, d.val.2, true⟩ =
        avgB G (W l) (img h (base l) l d.val.1) d.val.2 (2 * h + 1) (offP h) (ordG h) := by
    change avgB G (W l) (up h m k l (img h (base (l + 1)) (l + 1) d.val.1))
      d.val.2 (2 * h + 1) (offP h) (ordG h) = _
    rw [up_img h m k base l (hl.trans_le hjk) (base_up h m k c j l hl (hl.trans_le hjk))
      d.val.1 d.property.1]
  have hExact := straight_extension_averages G (h := h) (j := j) μ (nn h m k) hDim base W
    (V μ (base j)) (offP h) (ordG h) (ordG h) (ordG_perm h) (ordG_perm h) (offP_inM h)
    (fun d => (straight_on_box_positive (i := 0) (Nat.zero_le j) hjk c μ V d).1)
    hChartRel
  obtain ⟨a, he⟩ := reg_bond_coordinates hi (hSize i hi) (base i) μ b hb hb'
  let b₀ : Bond (nn h m k i) := ⟨img h (base i) i a.val.1, a.val.2, true⟩
  have hCanonical : (A i).val b₀ = (W i).val b₀ := by
    apply hAgree i hi.le a.val.2 a.val.1 a.property.1
      ((region_iff hi.le a.property.1).2 a.property.2.1)
    rw [← ev_eq_smul]
    exact (region_iff hi.le (lat_add (Lz_odd h) (Lz_one h) a.property.1
      (ev_lat (Lz_odd h) (Lz_one h) i a.val.2))).2 a.property.2.2
  have hValue : (A i).val b₀ = (straightExtension h m k j V i).val b₀ := by
    rw [hCanonical, hExact i hi.le a,
      (straight_on_box_positive hi.le hjk c μ V a).1]
  change b = (if b.pos then b₀ else b₀.rev) at he
  change (A i).val b = (straightExtension h m k j V i).val b
  by_cases hp : b.pos = true
  · rw [ite_eq_left hp] at he
    rwa [he]
  · rw [ite_eq_right hp] at he
    rw [he, Config.val_rev, Config.val_rev, hValue]


section Chains

open Lattices SeqDom SequenceAverages RetainedInteriorParentChain
  MeanTransports GroupMean SupportCont

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The point of the one-step block identified by the finer site. -/
def chainPoint (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) : Pts (hS S) :=
  Classical.choose (offP_surj _ (Classical.choose_spec (parent_offset S hj x)).1)

theorem chainPoint_site (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) :
    x = ofs (up (hS S) S.mT S.k j (parent S j x)) (offP (hS S) (chainPoint S hj x)) := by
  unfold chainPoint
  rw [Classical.choose_spec (offP_surj _ (Classical.choose_spec (parent_offset S hj x)).1)]
  exact (Classical.choose_spec (parent_offset S hj x)).2

/-- Transport along the actual chain from its final parent to the finer site. -/
def chainTransport (S : SeqDom) (t : TransportRule) (U : Cfg[S]) (m : ℕ) (x : Level[S,m]) :
    ∀ r, m + r ≤ S.k → GLN
  | 0, _ => 1
  | r + 1, hr =>
    let z := chainSite S m x r
    let y := parent S (m + r) z
    let p := chainPoint S (show m + r < S.k by omega) z
    blockTransport t (averaged S U (m + r)) (up (hS S) S.mT S.k (m + r) y) (hS S) p *
      chainTransport S t U m x r (by omega)

/-- The exponent bound on each mean transport in the chain. The
fixed-path transport has no mean-domain requirement. -/
def ChainMeanDomain (S : SeqDom) (t : TransportRule) (U : Cfg[S]) (m : ℕ)
    (x : Level[S,m]) (r : ℕ) (hr : m + r ≤ S.k) : Prop :=
  ∀ i (hi : i < r), t = .mean →
    let z := chainSite S m x i
    let y := parent S (m + i) z
    let p := chainPoint S (show m + i < S.k by omega) z
    ∀ a, ‖expsG (averaged S U (m + i)) (up (hS S) S.mT S.k (m + i) y) (hS S) p a‖ ≤ 1 / 512

private theorem meanV_unitary_conj {k : ℕ} (hk : 0 < k) (u : GLN) (hu : IsU u)
    {Y : Fin k → Mat} (hY : ∀ i, ‖Y i‖ ≤ 1 / 512) :
    meanV (fun i => Ad u (Y i)) = Ad u (meanV Y) := by
  have hExps : ∀ i, ‖Ad u (Y i)‖ ≤ 1 / 512 := by
    intro i
    rw [opNorm_Ad_unitary hu]
    exact hY i
  have hMean : ‖Ad u (meanV Y)‖ ≤ 1 / 256 := by
    rw [opNorm_Ad_unitary hu]
    exact (meanV_spec hk hY).1
  exact (meanV_unique hk hExps hMean (solves_Ad u Y (meanV Y) (meanV_spec hk hY).2)).symm

private theorem mean_unitary_conj {k : ℕ} (hk : 0 < k) (u v : GLN) (hu : IsU u)
    {Y : Fin k → Mat} (hY : ∀ i, ‖Y i‖ ≤ 1 / 512) (W : GLN) :
    mean (fun i => Ad u (Y i)) (u * W * v) = u * mean Y W * v := by
  simp only [mean, meanV_unitary_conj hk u hu hY, ← Ad_smul, expU_Ad]
  group

theorem blockTransport_unitary_covariant {n : ℕ} [NeZero n] (t : TransportRule)
    (V : Config N n) (u : Site n → GLN) (y : Site n) (h : ℕ) (x : Pts h)
    (hu : IsU (u y)) (hY : t = .mean → ∀ i, ‖expsG V y h x i‖ ≤ 1 / 512) :
    blockTransport t (V.gauge u) y h x =
      u y * blockTransport t V y h x * (u (ofs y (offP h x)))⁻¹ := by
  cases t with
  | axial => exact holG_gauge V u y h x (suppOrd h x)
  | mean =>
    change trans (V.gauge u) y h x = u y * trans V y h x * (u (ofs y (offP h x)))⁻¹
    rw [RelativeAverage.trans, expsG_gauge, holG_gauge,
      mean_unitary_conj (card_ords_pos _) _ _ hu (hY rfl), RelativeAverage.trans]

set_option maxHeartbeats 1000000 in
-- Telescope the endpoint gauge matrices along the real lattice chain.
/-- Clause (i), covariance of the chain transport. The mean-rule
domain is the full small-exponent domain for unitary transformations. -/
theorem retained_chain_transport_covariance {S : SeqDom} (t : TransportRule)
    (U : Cfg[S]) (w : Level[S,0] → GLN) (hw : ∀ z, IsU (w z)) (m : ℕ) (x : Level[S,m]) :
    ∀ r (hr : m + r ≤ S.k), ChainMeanDomain S t U m x r hr →
      chainTransport S t (U.gauge w) m x r hr =
        w (SFCov.ups (hS S) S.mT S.k (m + r) (chainSite S m x r)) *
          chainTransport S t U m x r hr * (w (SFCov.ups (hS S) S.mT S.k m x))⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro hr _
    simp [chainTransport, chainSite]
  | succ r ih =>
    intro hr hDomain
    let j := m + r
    let z := chainSite S m x r
    let y := parent S j z
    let ζ := up (hS S) S.mT S.k j y
    have hj : j < S.k := by dsimp [j]; omega
    let p := chainPoint S hj z
    let v := w ∘ SFCov.ups (hS S) S.mT S.k j
    have hAvg : averaged S (U.gauge w) j = (averaged S U j).gauge v :=
      SFCov.Mpow_gauge (hS S) S.mT S.k U w j hj.le
    have hStep :
        blockTransport t (averaged S (U.gauge w) j) ζ (hS S) p =
          w (SFCov.ups (hS S) S.mT S.k (j + 1) y) *
            blockTransport t (averaged S U j) ζ (hS S) p *
              (w (SFCov.ups (hS S) S.mT S.k j z))⁻¹ := by
      rw [hAvg, blockTransport_unitary_covariant t (averaged S U j) v ζ
        (hS S) p (hw _) (hDomain r (Nat.lt_succ_self r))]
      have hz : z = ofs ζ (offP (hS S) p) := chainPoint_site S hj z
      rw [← hz]
      rfl
    have hLower := ih hj.le (fun i hi he => hDomain i (hi.trans (Nat.lt_succ_self r)) he)
    change chainTransport S t (U.gauge w) m x r hj.le =
      w (SFCov.ups (hS S) S.mT S.k j z) * chainTransport S t U m x r hj.le *
        (w (SFCov.ups (hS S) S.mT S.k m x))⁻¹ at hLower
    change blockTransport t (averaged S (U.gauge w) j) ζ (hS S) p *
        chainTransport S t (U.gauge w) m x r hj.le =
      w (SFCov.ups (hS S) S.mT S.k (j + 1) y) *
        (blockTransport t (averaged S U j) ζ (hS S) p *
          chainTransport S t U m x r hj.le) * (w (SFCov.ups (hS S) S.mT S.k m x))⁻¹
    rw [hStep, hLower]
    group

/-- Regard the site at level m+r as a site at level m. -/
def lowerSite (S : SeqDom) (m : ℕ) : ∀ r, Level[S,m + r] → Level[S,m]
  | 0 => id
  | r + 1 => fun z => lowerSite S m r (up (hS S) S.mT S.k (m + r) z)

theorem lowerSite_ups (S : SeqDom) (m : ℕ) :
    ∀ r (z : Level[S,m + r]),
      SFCov.ups (hS S) S.mT S.k m (lowerSite S m r z) = SFCov.ups (hS S) S.mT S.k (m + r) z := by
  intro r
  induction r with
  | zero => intro z; rfl
  | succ r ih =>
    intro z
    change SFCov.ups (hS S) S.mT S.k m
        (lowerSite S m r (up (hS S) S.mT S.k (m + r) z)) =
      SFCov.ups (hS S) S.mT S.k (m + r) (up (hS S) S.mT S.k (m + r) z)
    exact ih _

/-- Clause (ii), trivialisation on the supported sites and preservation
of every orientation of an averaged bond whose ends avoid them. -/
theorem retained_chain_transport_trivialisation {S : SeqDom} (t : TransportRule) (U : Cfg[S])
    (g : Level[S,0] → GLN) (hg : ∀ z, IsU (g z)) (m r : ℕ) (hr : m + r ≤ S.k)
    (P : Set (Level[S,m]))
    (hTop : ∀ y : Level[S,m + r], lowerSite S m r y ∉ P)
    (hMean : ∀ x ∈ P, ChainMeanDomain S t U m x r hr)
    (hInside : ∀ x ∈ P, g (SFCov.ups (hS S) S.mT S.k m x) = chainTransport S t U m x r hr)
    (hOutside : ∀ x ∉ P, g (SFCov.ups (hS S) S.mT S.k m x) = 1) :
    (∀ x ∈ P, chainTransport S t (U.gauge g) m x r hr = 1) ∧
      (∀ l, m + l ≤ S.k → ∀ b : Bond (nn (hS S) S.mT S.k (m + l)),
        lowerSite S m l b.site ∉ P → lowerSite S m l b.plus ∉ P →
        (averaged S (U.gauge g) (m + l)).val b = (averaged S U (m + l)).val b) := by
  constructor
  · intro x hx
    rw [retained_chain_transport_covariance t U g hg m x r hr (hMean x hx),
      ← lowerSite_ups S m r, hOutside _ (hTop _), hInside x hx, one_mul, mul_inv_cancel]
  · intro l hl b hb hb'
    have hAvg : averaged S (U.gauge g) (m + l) =
        (averaged S U (m + l)).gauge (g ∘ SFCov.ups (hS S) S.mT S.k (m + l)) :=
      SFCov.Mpow_gauge (hS S) S.mT S.k U g (m + l) hl
    rw [hAvg, Config.val_gauge]
    simp only [Function.comp_apply]
    rw [← lowerSite_ups S m l b.site, ← lowerSite_ups S m l b.plus,
      hOutside _ hb, hOutside _ hb', _root_.inv_one, one_mul, mul_one]

end Chains

end CoreLean.RetainedChainTransport
