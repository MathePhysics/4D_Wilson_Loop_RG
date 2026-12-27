module

public import CoreLean.RetainedAdmissiblePairChartBounds
public import CoreLean.CubeContourBall
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The averages of a gauge transform of a small move are defined — `lem:average-domain`

The average `M^n(𝐔)` of a complex configuration is defined at a bond where the transports and the
loops of the averages below it are in the open charts of the group mean (`Scales.IsAverageDefined`).
A unitary gauge transformation does not change these conditions (upstream's `QGood1_gauge_unitary`),
one with values in `GL_N(ℂ)` does.  Here the conditions of a small move `e^{iX}U` of a regular gauge
field are proved with room: the loops lie in a ball of any given radius.  A transformation near `1`
multiplies the distance of a loop from `1` by a bounded factor, so that the averages of
`(e^{iX}U)^g` are defined too.

## Main statements

* `CoreLean.RelativeAverage.goodAt_gauge_of_loopsIn`: loops in a small ball give the charts of the
  transports and of the loops after a gauge transformation near `1`.
* `CoreLean.SFCov.QGood1_of_isBlockClosed`: the conditions of the average from those on every level.
* `CoreLean.WilsonLoop.Scales.isAverageDefined_congr`: whether the average at a bond is defined
  depends on the configuration on the bonds of its two blocks only.
* `CoreLean.WilsonLoop.exists_isAverageDefined_gauge_moveC`: the averages of `(e^{iX}U)^g` are
  defined.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:average`, `lem:average-domain`(ii),
  `prop:relative-average-order`, `def:gauged-move`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The norm of a transport and of its inverse**: at most `c^{|γ|}` if the values on the bonds of
the path and their inverses have norms at most `c`, `c ≥ 1`. -/
theorem Config.norm_hol_le_pow {n : ℕ} [NeZero n] {V : Config N n} {c : ℝ} (hc : 1 ≤ c)
    (γ : List (Bond n))
    (h : ∀ t ∈ γ, ‖(V.val t : Mat)‖ ≤ c ∧ ‖(((V.val t)⁻¹ : GLN) : Mat)‖ ≤ c) :
    ‖(V.hol γ : Mat)‖ ≤ c ^ γ.length ∧ ‖(((V.hol γ)⁻¹ : GLN) : Mat)‖ ≤ c ^ γ.length := by
  induction γ with
  | nil => simpa using norm_one_mat_le (N := N)
  | cons t γ ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    rw [Transports.hol_cons, mul_inv_rev, Units.val_mul, Units.val_mul, List.length_cons]
    exact ⟨((norm_mul_le _ _).trans (mul_le_mul h.1.1 h₁ (norm_nonneg _) (by linarith))).trans_eq
        (pow_succ' _ _).symm,
      ((norm_mul_le _ _).trans (mul_le_mul h₂ h.1.2 (norm_nonneg _) (by positivity))).trans_eq
        (pow_succ _ _).symm⟩

namespace RelativeAverage

open LatticePaths BlockPaths AverageHolo AxialReference StraightExtension RegularAverages

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}

/-- **Loops in a small ball give the open charts after a gauge transformation near `1`** (Core,
`def:average`, `lem:average-domain`): if the loops of a bond lie in the ball of radius `ρ`,
`2¹⁵ 4^L ρ ≤ 1`, the values on the bonds of its two blocks and their inverses have norms at most `2`
and `u` is within `1/4` of `1` at the ends of the bond, the transports of `V^u` from the two ends
and the loops of `V^u` are in the charts of the group mean. -/
theorem goodAt_gauge_of_loopsIn (hn : 4 * h + 2 ≤ n) {V : Config N n} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : 2 ^ 15 * 4 ^ (2 * h + 1) * ρ ≤ 1) (hV : LoopsIn (Average.InBall ρ) V y μ h)
    (hb : ∀ ν z, BoxBond y h μ ν z →
      ‖(V ν z : Mat)‖ ≤ 2 ∧ ‖(((V ν z)⁻¹ : GLN) : Mat)‖ ≤ 2)
    {u : Site n → GLN} (hu : ‖(u y : Mat) - 1‖ ≤ 1 / 4)
    (hu' : ‖(u (cPlus y μ h) : Mat) - 1‖ ≤ 1 / 4) :
    GoodAt (V.gauge u) y h ∧ GoodAt (V.gauge u) (cPlus y μ h) h ∧ LoopsGood (V.gauge u) y μ h := by
  -- the four factors of a loop
  have hloop (x : Pts h) (Γ Γ' : Ords (offP h x)) :
      V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x
        Γ Γ') = holG V y h x Γ * V.hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) *
          (holG V (cPlus y μ h) h x Γ')⁻¹ * (V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)))⁻¹ := by
    simp only [lpath, hol_append, rv, Transports.hol_rev, holG, cPlus]
  set T := V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) with hT
  -- the quotients of two loops
  have hρ₁ : ρ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ 4 ^ (2 * h + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hρ' : (ρ + ρ) / (1 - ρ) ≤ 4 * ρ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the straight path from `c₋` to `c₊`
  have hbox : ∀ t ∈ segZ μ y ((2 * h + 1 : ℕ) : ℤ),
      (Bm y h t.site ∨ Bp y h μ t.site) ∧ (Bm y h t.plus ∨ Bp y h μ t.plus) := by
    have := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
    rwa [ofs_zero] at this
  have hval {t : Bond n} (ht : (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) :
      ‖(V.val t : Mat)‖ ≤ 2 ∧ ‖(((V.val t)⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    obtain ⟨z, ν, s⟩ := t
    obtain ⟨h₁, h₂⟩ := ht
    cases s
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at h₂
      have := hb ν (z - unit n ν) ⟨h₂, by rwa [sub_add_cancel]⟩
      simpa only [Config.val, Bool.false_eq_true, ↓reduceIte, _root_.inv_inv] using this.symm
    · simp only [Bond.plus, ↓reduceIte] at h₂
      simpa only [Config.val, ↓reduceIte] using hb ν z ⟨h₁, h₂⟩
  have hTn : ‖((T⁻¹ : GLN) : Mat)‖ * ‖((T⁻¹⁻¹ : GLN) : Mat)‖ ≤ 4 ^ (2 * h + 1) := by
    obtain ⟨h₁, h₂⟩ := Config.norm_hol_le_pow one_le_two _ fun t ht ↦ hval (hbox t ht)
    rw [length_segZ, Int.natAbs_natCast, ← hT] at h₁ h₂
    rw [_root_.inv_inv, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    exact mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)
  have hρ₂ : 4 ^ (2 * h + 1) * (4 * ρ) ≤ 1 / 8192 := by linarith
  have hρ₃ : 4 * ρ ≤ 1 / 8192 := by
    refine le_trans ?_ hρ₂
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  -- the quotients of the transports after the transformation
  have hq₁ (x : Pts h) (i) : ‖(quotG V y h x i : Mat) - 1‖ ≤ 1 / 8192 := by
    refine le_trans ?_ hρ₃
    have e : quotG V y h x i =
        V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (enumG h x i) (firstG h x)) *
        (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (firstG h x)))⁻¹ := by
      rw [hloop, hloop, quotG]
      group
    rw [e]
    exact (Units.norm_mul_inv_sub_one_le _ _ (hV x _ _) (hV x _ _) (by linarith)).trans hρ'
  have hq₂ (x : Pts h) (i) : ‖(quotG V (cPlus y μ h) h x i : Mat) - 1‖ ≤ 1 / 8192 := by
    refine le_trans ?_ hρ₂
    have e : quotG V (cPlus y μ h) h x i = T⁻¹ *
        (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (enumG h x i)))⁻¹ *
        V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (firstG h x)) * T⁻¹⁻¹ := by
      rw [hloop, hloop, quotG]
      group
    rw [e, mul_assoc T⁻¹]
    exact Units.norm_conj_sub_one_le _ hTn
      ((Units.norm_inv_mul_sub_one_le _ _ (hV x _ _) (hV x _ _) (by linarith)).trans hρ')
  have hgood {w : Site n} (hw : ‖(u w : Mat) - 1‖ ≤ 1 / 4)
      (hq : ∀ x i, ‖(quotG V w h x i : Mat) - 1‖ ≤ 1 / 8192) : GoodAt (V.gauge u) w h := by
    have hq' (x) (i) : ‖(quotG (V.gauge u) w h x i : Mat) - 1‖ ≤ 1 / 4096 := by
      have e : quotG (V.gauge u) w h x i = u w * quotG V w h x i * (u w)⁻¹ := by
        simp only [quotG, holG_gauge]; group
      rw [e]
      exact (Units.norm_conj_sub_one_le _ (Units.norm_mul_norm_inv_le_two norm_one_mat_le _ hw)
        (hq x i)).trans (by norm_num)
    exact ⟨fun x i ↦ (hq' x i).trans_lt (by norm_num), fun x ↦
      (RetainedAdmissiblePair.expsG_bound_of_quot (by norm_num) le_rfl (hq' x)).trans_lt
        (by norm_num)⟩
  refine ⟨hgood hu hq₁, hgood hu' hq₂, fun x Γ Γ' ↦ ?_⟩
  rw [hol_lpath_gauge]
  exact (Units.norm_conj_sub_one_le _ (Units.norm_mul_norm_inv_le_two norm_one_mat_le _ hu)
    (hV x Γ Γ')).trans_lt (by linarith)

end RelativeAverage

namespace SFCov

open MultiscaleAverages RelativeAverage

variable {h m k : ℕ}

/-- **The conditions of the average on every level** (Core, `def:average`): on a family of sites
which contains the blocks below its points, the average is defined at the bonds of the family if on
every level the transports and the loops of the bonds of the family are in their charts. -/
theorem QGood1_of_isBlockClosed {J : ℕ} (hJ : J ≤ k) {Y : ∀ l, Set (Site (nn h m k l))}
    (hY : IsBlockClosed J Y) {U : Config N (nn h m k 0)}
    (H : ∀ l < J, ∀ b ∈ Form1.bondsIn (· ∈ Y (l + 1)),
      GoodAt (Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U l) (up h m k l b.2) h ∧
        GoodAt (Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U l)
          (cPlus (up h m k l b.2) b.1 h) h ∧
        LoopsGood (Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U l) (up h m k l b.2) b.1
          h) :
    ∀ l ≤ J, ∀ b ∈ Form1.bondsIn (· ∈ Y l), QGood1 h m k U l b.1 b.2 := by
  intro l
  induction l with
  | zero => exact fun _ _ _ ↦ trivial
  | succ l ih =>
    rintro hl ⟨κ, y⟩ hb
    obtain ⟨h₁, h₂, h₃⟩ := H l hl _ hb
    obtain ⟨hy, hy'⟩ := Form1.mem_bondsIn.1 hb
    have hbox (z) (hz : InBoxB (up h m k l y) h κ z) : z ∈ Y l :=
      mem_of_inBoxB_up (by omega) (hY l hl y hy) (hY l hl _ hy') hz
    exact ⟨h₁, h₂, h₃, fun ν z hz ↦
      ih (by omega) (ν, z) (Form1.mem_bondsIn.2 ⟨hbox z hz.1, hbox _ hz.2⟩)⟩

/-- The cone of a bond of a family of sites which contains the blocks below its points consists of
bonds of the family. -/
theorem coneB_of_isBlockClosed {J : ℕ} (hJ : J ≤ k) {Y : ∀ l, Set (Site (nn h m k l))}
    (hY : IsBlockClosed J Y) {P : Fin 4 → Site (nn h m k 0) → Prop}
    (hP : ∀ b ∈ Form1.bondsIn (· ∈ Y 0), P b.1 b.2) :
    ∀ l ≤ J, ∀ b ∈ Form1.bondsIn (· ∈ Y l), SFLocality.ConeB h m k P l b.1 b.2 := by
  intro l
  induction l with
  | zero => exact fun _ ↦ hP
  | succ l ih =>
    rintro hl ⟨κ, y⟩ hb ν z hz
    obtain ⟨hy, hy'⟩ := Form1.mem_bondsIn.1 hb
    have hbox (z) (hz : InBoxB (up h m k l y) h κ z) : z ∈ Y l :=
      mem_of_inBoxB_up (by omega) (hY l hl y hy) (hY l hl _ hy') hz
    exact ih (by omega) (ν, z) (Form1.mem_bondsIn.2 ⟨hbox z hz.1, hbox _ hz.2⟩)

end SFCov

namespace WilsonLoop

open MultiscaleAverages RelativeAverage AverageHolo

variable {G : GaugeGroup N}

/-- The base point of a point of `T^{(l)}` whose block lies in `W` lies in `W`. -/
theorem Scales.ups_cast_mem_of_mem_sitesWithBlocksIn {S : Scales} {l : ℕ} (hl : l ≤ S.k)
    {W : Finset (Site S.size)} {z : Site (nn S.blockRadius S.mT S.k l)}
    (hz : z ∈ sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) l) :
    (SFCov.ups S.blockRadius S.mT S.k l z).cast S.size_eq_nn.symm ∈ W := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (Scales.cellNum_eq_nn hl) z
  have e : (SFCov.ups S.blockRadius S.mT S.k l (y.cast (Scales.cellNum_eq_nn hl))).cast
      S.size_eq_nn.symm = (S.cells l hl).centre y := by
    rw [Scales.ups_cast hl, Site.cast_cast, Site.cast_rfl]
  have hy := (Scales.cast_mem_sitesWithBlocksIn_iff hl y).1 hz
  exact (congrArg (· ∈ W) e).mpr (hy ((S.cells l hl).centre_mem_sites y))

/-- **An average which is defined with room is defined after a gauge transformation near `1`**
(Core, `def:average`, `lem:average-domain`): let the loops of all averages of `V` below the bond `b`
of `T^{(n)}` lie in the ball of a radius `ρ` with `2¹⁵ 4^L ρ ≤ 1`, and let the averages of the
orders `l ≤ n` at the bonds whose blocks lie in those of `b`, and their inverses, have norms at most
`2`. Then `M^n(V^g)(b)` is defined for every `g` with values in `GL_N(ℂ)` within `1/4` of `1` on the
blocks of `b`. -/
theorem Scales.isAverageDefined_gauge_of_loopsIn {S : Scales} (hh : 1 ≤ S.blockRadius)
    (hmT : 2 ≤ S.mT) {n : ℕ} (hn : n ≤ S.k) {b : Fin 4 × Site (S.cellNum n)}
    {V : Config N S.size} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : 2 ^ 15 * 4 ^ (2 * S.blockRadius + 1) * ρ ≤ 1)
    (hL : ∀ l < n, ∀ b' ∈ Form1.bondsIn
      (· ∈ sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑(S.bondCells hn b)) (l + 1)),
      LoopsIn (Average.InBall ρ) (Mpow S.blockRadius S.mT S.k (fun _ ↦ True)
        (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn) l)
        (up S.blockRadius S.mT S.k l b'.2) b'.1 S.blockRadius)
    (hval : ∀ l (hl : l ≤ n) (b' : Fin 4 × Site (S.cellNum l)),
      S.bondCells (hl.trans hn) b' ⊆ S.bondCells hn b →
      ‖(S.complexAverage l (hl.trans hn) V b'.1 b'.2 : Mat)‖ ≤ 2 ∧
        ‖(((S.complexAverage l (hl.trans hn) V b'.1 b'.2)⁻¹ : GLN) : Mat)‖ ≤ 2)
    {g : Site S.size → GLN} (hg : ∀ x ∈ S.bondCells hn b, ‖(g x : Mat) - 1‖ ≤ 1 / 4) :
    S.IsAverageDefined n hn (V.gauge g) b := by
  let Y : ∀ l, Set (Site (nn S.blockRadius S.mT S.k l)) :=
    sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑(S.bondCells hn b))
  have hY : IsBlockClosed n Y := isBlockClosed_sitesWithBlocksIn _ _ _
  -- the averages as configurations of the lattices of upstream
  have hMpow {l : ℕ} (hl : l ≤ S.k) :
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (V.cast S.size_eq_nn) l =
        (S.complexAverage l hl V).cast (Scales.cellNum_eq_nn hl) := by
    funext μ y
    obtain ⟨y, rfl⟩ := Site.cast_surjective (Scales.cellNum_eq_nn hl) y
    rw [Config.cast_apply_cast]
    rfl
  have hsize (l) : 4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k l := by
    have : (2 * S.blockRadius + 1) ^ 2 ≤ (2 * S.blockRadius + 1) ^ (S.mT + (S.k - l)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    unfold nn
    nlinarith
  have hQ : SFCov.QGood1 S.blockRadius S.mT S.k ((V.gauge g).cast S.size_eq_nn) n b.1
      (b.2.cast (Scales.cellNum_eq_nn hn)) := by
    refine SFCov.QGood1_of_isBlockClosed (h := S.blockRadius) (m := S.mT) hn hY
      (fun l hl b₁ hb₁ ↦ ?_) n le_rfl
      (b.1, b.2.cast (Scales.cellNum_eq_nn hn))
      ((Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hn b).2 subset_rfl)
    obtain ⟨κ, y⟩ := b₁
    obtain ⟨hy, hy'⟩ := Form1.mem_bondsIn.1 hb₁
    have hlk : l < S.k := hl.trans_le hn
    have hbox (z) (hz : InBoxB (up S.blockRadius S.mT S.k l y) S.blockRadius κ z) : z ∈ Y l :=
      mem_of_inBoxB_up hlk (hY l hl y hy) (hY l hl _ hy') hz
    have hgY (z) (hz : z ∈ Y l) : ‖(g ((SFCov.ups S.blockRadius S.mT S.k l z).cast
        S.size_eq_nn.symm) : Mat) - 1‖ ≤ 1 / 4 := by
      exact hg _ (Scales.ups_cast_mem_of_mem_sitesWithBlocksIn hlk.le hz)
    rw [Config.cast_gauge, SFCov.Mpow_gauge _ _ _ _ _ _ hlk.le]
    refine goodAt_gauge_of_loopsIn (ρ := ρ) ?_ hρ₀ hρ ?_ ?_ ?_ ?_
    · have := hsize l; omega
    · exact hL l hl _ hb₁
    · intro ν z hz
      obtain ⟨z, rfl⟩ := Site.cast_surjective (Scales.cellNum_eq_nn hlk.le) z
      have hz' : (ν, z.cast (Scales.cellNum_eq_nn hlk.le)) ∈ Form1.bondsIn (· ∈ Y l) :=
        Form1.mem_bondsIn.2 ⟨hbox _ hz.1, hbox _ hz.2⟩
      have := hval l hl.le (ν, z)
        ((Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hlk.le (ν, z)).1 hz')
      rw [hMpow hlk.le, Config.cast_apply_cast]
      exact this
    · exact hgY _ (hY l hl y hy ⟨0, AxialReference.inM_zero _, (LatticePaths.ofs_zero _).symm⟩)
    · exact hgY _ (cPlus_up hlk y κ ▸
        hY l hl _ hy' ⟨0, AxialReference.inM_zero _, (LatticePaths.ofs_zero _).symm⟩)
  refine SFCov.QGood1_local hsize n b.1 _ (SFCov.coneB_of_isBlockClosed (h := S.blockRadius)
    (m := S.mT) hn hY (fun c hc ↦ ?_) n le_rfl (b.1, b.2.cast (Scales.cellNum_eq_nn hn))
    ((Scales.cast_mem_bondsIn_sitesWithBlocksIn_iff hn b).2 subset_rfl)) hQ
  obtain ⟨ν, z⟩ := c
  obtain ⟨z, rfl⟩ := Site.cast_surjective S.size_eq_nn z
  obtain ⟨hz, hz'⟩ := Form1.mem_bondsIn.1 hc
  have h₁ := Scales.ups_cast_mem_of_mem_sitesWithBlocksIn (Nat.zero_le S.k) hz
  have h₂ := Scales.ups_cast_mem_of_mem_sitesWithBlocksIn (Nat.zero_le S.k) hz'
  rw [SFCov.ups, id_eq, Site.cast_cast, Site.cast_rfl] at h₁
  rw [SFCov.ups, id_eq, Site.cast_add_unit, Site.cast_cast, Site.cast_rfl] at h₂
  rw [Config.cast_apply_cast, Config.cast_apply_cast]
  exact (Config.eqOnBondsIn_restrictOn (S.bondCells hn b) (V.gauge g) (ν, z)
    (mem_bondsIn.2 ⟨h₁, h₂⟩)).symm

/-- **Whether the average at a bond is defined depends on the configuration on the bonds of its two
blocks only** (Core, `lem:average`(ii), `lem:average-domain`). -/
theorem Scales.isAverageDefined_congr {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {b : Fin 4 × Site (S.cellNum n)} {U U' : Config N S.size}
    (h : EqOnBondsIn (S.bondCells hn b) U U') :
    S.IsAverageDefined n hn U b ↔ S.IsAverageDefined n hn U' b := by
  have e : U.restrictOn (S.bondCells hn b) = U'.restrictOn (S.bondCells hn b) := by
    funext μ x
    simp only [Config.restrictOn]
    split_ifs with hb
    exacts [h _ hb, rfl]
  rw [Scales.IsAverageDefined, e, Scales.IsAverageDefined]

/-- `e^A W` and its inverse have norms at most `2` for `W ∈ G` and `‖A‖ ≤ 1/4`. -/
theorem norm_expU_mul_le_two [NeZero N] {A : Mat} (hA : ‖A‖ ≤ 1 / 4) {W : GLN}
    (hW : W ∈ G.carrier) :
    ‖((expU A * W : GLN) : Mat)‖ ≤ 2 ∧ ‖(((expU A * W)⁻¹ : GLN) : Mat)‖ ≤ 2 := by
  have hexp {A : Mat} (hA : ‖A‖ ≤ 1 / 4) : ‖NormedSpace.exp A‖ ≤ 2 := by
    have h := RetainedSmallField.norm_exp_sub_one_le_two (hA.trans (by norm_num))
    calc _ = ‖1 + (NormedSpace.exp A - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + 2 * ‖A‖ := (norm_add_le _ _).trans (add_le_add norm_one_mat_le h)
      _ ≤ 2 := by linarith
  constructor
  · rw [Units.val_mul, expU_val]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hexp hA)
      (RetainedSmallField.norm_unit_le_one (G.unitary _ hW)) (norm_nonneg _)
      two_pos.le).trans_eq (mul_one _))
  · rw [mul_inv_rev, Units.val_mul, expU_inv, expU_val]
    exact (norm_mul_le _ _).trans ((mul_le_mul
      (RetainedSmallField.norm_unit_le_one (G.unitary _ (inv_mem hW))) (hexp (by rwa [norm_neg]))
      (norm_nonneg _) one_pos.le).trans_eq (one_mul _))

/-- **The averages of a gauge transform of a small move are defined** (Core,
`lem:average-domain`(ii), for `eq:gauged-move`): there is `c > 0`, depending on `G` and `L`, such
that for `m_𝕋 ≥ 2`, a gauge field `U` with plaquettes at most `α (a₀/a_n)²` on the blocks of a bond
`b` of `T^{(n)}`, a form `X` with values in `𝔤^c` and `L^n ‖X‖ ≤ t` on the bonds of these blocks,
`0 ≤ α ≤ c`, `t ≤ c`, and a gauge transformation `g` with values in `GL_N(ℂ)` within `1/4` of `1` on
these blocks, the average of `(e^{iX}U)^g` is defined at `b`. -/
theorem exists_isAverageDefined_gauge_moveC [NeZero N] [CompactSpace G.carrier] {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → 2 ≤ S.mT →
      ∀ {n : ℕ} {hn : n ≤ S.k} {U : GField G S.size} {X : Form1 N S.size}
        {b : Fin 4 × Site (S.cellNum n)} {α t : ℝ}, 0 ≤ α → α ≤ c → t ≤ c →
      S.PlaqLeOnBlocks hn b U α → (∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC) →
      S.NormLeOnBlocks hn b X t → ∀ g : Site S.size → GLN,
      (∀ x ∈ S.bondCells hn b, ‖(g x : Mat) - 1‖ ≤ 1 / 4) →
      S.IsAverageDefined n hn ((moveC U.toConfig X).gauge g) b := by
  obtain ⟨c₁, hc₁, K₁, hK₁, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G G.isClosed_mats hh
  obtain ⟨c₂, hc₂, K₂, hK₂, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hh
  obtain ⟨c₃, hc₃, hfield⟩ := exists_fieldAverage_eq_complexAverage
    G.isLogRadius_logRadius hh
  set ρ : ℝ := (2 ^ 15 * 4 ^ (2 * h + 1))⁻¹ with hρ
  obtain ⟨c₄, hc₄, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK₁
    (show 0 < ρ by positivity)
  refine ⟨min (min c₁ c₂) (min c₃ (min (c₄ / 2) (1 / (4 * (K₂ + 1))))), by positivity, ?_⟩
  rintro S rfl hmT n hn U X b α t hα hαc htc hU hXl hX g hg
  simp only [le_min_iff] at hαc htc
  obtain ⟨⟨hα₁, hα₂⟩, hα₃, hα₄, -⟩ := hαc
  obtain ⟨⟨ht₁, ht₂⟩, -, ht₄, ht₅⟩ := htc
  have ht : 0 ≤ t := hX.nonneg
  set V := moveC U.toConfig X with hVdef
  -- the loops of the move lie in the ball of the radius `ρ`
  have hL := hloops (S := S.torusSeqDom) rfl hn (GField.isGField_toConfig (U.cast S.size_eq_nn)) hα
    hα₁ ht ht₁ (hU.regionBoundsOn hX)
  refine Scales.isAverageDefined_gauge_of_loopsIn hh hmT hn (ρ := ρ) (by positivity)
    (by rw [hρ, mul_inv_cancel₀ (by positivity)]) (fun l hl b' hb' ↦ ?_)
    (fun l hl b' hb' ↦ ?_) hg
  · rw [moveC_cast, ← GField.toConfig_cast]
    exact (hL l hl b' hb').mono fun W hW ↦ hW.trans (hrad _ (by linarith))
  -- the averages of the move are `e^{iB}` times those of the gauge field
  have H := hexp rfl hmT hα hα₂ ht₂ (hU.of_subset hl hb') (fun c hc ↦ hXl c (bondsIn_mono hb' hc))
    (hX.of_subset hl hb')
  have hK : ‖Complex.I • S.averageExponent l (hl.trans hn) U.toConfig X b'‖ ≤ 1 / 4 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine H.norm_le.trans ?_
    rw [le_div_iff₀ (by positivity)] at ht₅
    nlinarith
  rw [H.complexAverage_eq, ← hfield rfl hα hα₃ (hU.of_subset hl hb')]
  exact norm_expU_mul_le_two hK (Subtype.prop _)

end WilsonLoop

end CoreLean
