module

public import CoreLean.GridOps
public import CoreLean.UnitLatticeIVIso
public import CoreLean.WilsonLoop.Core.MeanBaseChange

@[expose] public section

/-! # Configurations which agree on boxes up to a permutation of the directions

BALABAN_CORE.tex, `def:grid-maps`(iii) and `lem:permuted-grid-maps`, for the permuted grid maps with all signs positive. Such a
map carries the bond `(y + v, μ)` to the bond `(y' + Pv, σ(μ))`, `(Pv)_{σ(μ)} = v_μ`. Two configurations *agree on the boxes of
the radius `R` around `y` and `y'` along `σ`* (`AgreeP`) if they take the same values at these bonds; this is `AgreeOn` for the
permuted configuration `P_*V` (`AgreeP.toOn`), so that the lemmata on `AgreeOn` and the covariance of the averages and of the
transports under the coordinate permutations (`SignedPerm.avgG_config`, `SignedPerm.trans_config`) give those on `AgreeP`.
The transport `𝐔(y, x)` is a mean over the paths of `𝐆(y, x)` relative to the first of them, and a permutation changes the
first path; the mean does not depend on it if the paths are close to one another (`GoodAt`). For `σ = 1` no such condition is
needed.
* `dirP`, `AgreeP`, `AgreeP.toOn`, `AgreeP.shift`, `AgreeP.mono`;
* `avgG_agreeP`, `Mcfg_agreeP`, `Mpow_agreeP`; `trans_agreeP`; `LevGood`, `Wlev_agreeP`, `Wf_agreeP`;
* `lap_agreeP`, `Ncon_agreeP`, `DeltaS_agreeP`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths SmallFieldDecay SmallFieldBlocks SequenceOperators Blocks MultiscaleAverages LevelsBridge RelativeAverage
  AxialStraightLattice BlockPaths RetainedSmallField

open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The coordinate permutation `σ` as a signed permutation with all signs positive. -/
def dirP (σ : Equiv.Perm (Fin 4)) : SignedPerm := ⟨σ, fun _ => false⟩

lemma dirP_intP (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) : (dirP σ).intP v = v ∘ σ.symm := rfl

lemma dirP_inv {n : ℕ} (σ : Equiv.Perm (Fin 4)) (y : Site n) : (dirP σ).inv y = fun μ => y (σ μ) := by
  funext μ
  simp [SignedPerm.inv, SignedPerm.sgn, dirP]

lemma dirP_apply {n : ℕ} (σ : Equiv.Perm (Fin 4)) (y : Site n) : (dirP σ).apply y = fun ν => y (σ.symm ν) := by
  funext ν
  simp [SignedPerm.apply, SignedPerm.sgn, dirP]

/-- **Configurations agreeing on boxes along `σ`**: `V'_{σ(μ)}(y' + Pv) = V_μ(y + v)` for `|v_i| ≤ R`. -/
def AgreeP (σ : Equiv.Perm (Fin 4)) {n n' : ℕ} (V : Config N n) (V' : Config N n') (y : Site n) (y' : Site n') (R : ℕ) : Prop :=
  ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, V' (σ μ) (ofs y' (v ∘ σ.symm)) = V μ (ofs y v)

section Basic

variable {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}

/-- The values of the permuted configuration. -/
lemma config_dirP (V : Config N n) (y : Site n) (v : Fin 4 → ℤ) (μ : Fin 4) :
    (dirP σ).config 0 V (σ μ) (ofs ((dirP σ).apply y) (v ∘ σ.symm)) = V μ (ofs y v) := by
  show V (σ.symm (σ μ)) ((dirP σ).inv (ofs ((dirP σ).apply y) (v ∘ σ.symm) - 0)) = _
  rw [Equiv.symm_apply_apply, sub_zero, dirP_inv, dirP_apply]
  congr 1
  funext i
  simp [ofs]

/-- **Agreement along `σ` is agreement with the permuted configuration.** -/
theorem AgreeP.toOn (h : AgreeP σ V V' y y' R) : AgreeOn ((dirP σ).config 0 V) V' ((dirP σ).apply y) y' R := by
  intro w hw ν
  obtain ⟨μ, rfl⟩ := σ.surjective ν
  have hv : w = (w ∘ σ) ∘ σ.symm := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [hv, h (w ∘ σ) (fun i => hw _) μ, config_dirP]

/-- The agreement of a configuration with its permutation. -/
lemma agreeP_config (V : Config N n) (y : Site n) (R : ℕ) : AgreeP σ V ((dirP σ).config 0 V) y ((dirP σ).apply y) R :=
  fun v _ μ => config_dirP V y v μ

lemma AgreeOn.toP (h : AgreeOn V V' y y' R) : AgreeP 1 V V' y y' R := h

lemma AgreeP.shift (h : AgreeP σ V V' y y' R) (w : Fin 4 → ℤ) (R' : ℕ) (hw : ∀ i, |w i| + R' ≤ R) :
    AgreeP σ V V' (ofs y w) (ofs y' (w ∘ σ.symm)) R' := by
  intro v hv μ
  rw [ofs_ofs, ofs_ofs]
  refine h (w + v) (fun i => ?_) μ
  have := hw i
  have := hv i
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by omega)

lemma AgreeP.mono (h : AgreeP σ V V' y y' R) {R' : ℕ} (hR : R' ≤ R) : AgreeP σ V V' y y' R' :=
  fun v hv μ => h v (fun i => (hv i).trans (by exact_mod_cast hR)) μ

lemma single_comp_symm (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) (c : ℤ) :
    (Pi.single μ c : Fin 4 → ℤ) ∘ σ.symm = Pi.single (σ μ) c := by
  funext ν
  rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.symm_apply_eq]

end Basic

section Averages

open AverageHolo

/-- **The averages `M(𝐔)` of configurations agreeing along `σ` agree.** -/
lemma avgG_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeP σ V V' y y' R) (inN : GLN → Prop) (log : GLN → Mat) (κ : Fin 4) (hh : ℕ)
    (L : ℤ) (hR : 5 * (hh : ℤ) + |L| + 1 ≤ R) :
    avgG inN log V' y' (σ κ) hh L = avgG inN log V y κ hh L := by
  have h1 := (dirP σ).avgG_config inN log 0 y V κ hh L
  rw [add_zero] at h1
  exact (avgG_agree h.toOn inN log (σ κ) hh L hR).trans h1

variable (hh : ℕ) {m k m' k' : ℕ}

/-- **The relative averages of configurations agreeing along `σ` agree on the coarse boxes.** -/
lemma Mcfg_agreeP {σ : Equiv.Perm (Fin 4)} (inN : GLN → Prop) (log : GLN → Mat) {j : ℕ} (hj : j < k) (hj' : j < k')
    {V : Config N (nn hh m k j)} {V' : Config N (nn hh m' k' j)} {y : Site (nn hh m k (j + 1))}
    {y' : Site (nn hh m' k' (j + 1))} {R R' : ℕ} (hA : AgreeP σ V V' (up hh m k j y) (up hh m' k' j y') R)
    (hR : (2 * hh + 1) * R' + 5 * hh + (2 * hh + 1) + 1 ≤ R) :
    AgreeP σ (Mcfg hh m k inN log j V) (Mcfg hh m' k' inN log j V') y y' R' := by
  intro v hv κ
  show AverageHolo.avgG inN log V' (up hh m' k' j (ofs y' (v ∘ σ.symm))) (σ κ) hh (2 * hh + 1) =
    AverageHolo.avgG inN log V (up hh m k j (ofs y v)) κ hh (2 * hh + 1)
  rw [up_ofs hh m' k' j hj', up_ofs hh m k j hj]
  refine avgG_agreeP (R := 5 * hh + (2 * hh + 1) + 1) (hA.shift (fun i => Lz hh * v i) _ fun i => ?_) inN log κ hh _ ?_
  · have h1 := hv i
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    rw [abs_mul, abs_of_nonneg hL]
    have h2 : Lz hh * |v i| ≤ Lz hh * (R' : ℤ) := mul_le_mul_of_nonneg_left h1 hL
    have h3 : ((2 * hh + 1 : ℤ)) * (R' : ℤ) + 5 * hh + (2 * hh + 1) + 1 ≤ (R : ℤ) := by exact_mod_cast hR
    unfold Lz at h2 ⊢
    push_cast
    linarith only [h2, h3]
  · push_cast
    rw [abs_of_nonneg (by positivity)]

/-- **The multiscale averages of configurations agreeing along `σ` on fine boxes agree on the boxes of the levels.** -/
lemma Mpow_agreeP {σ : Equiv.Perm (Fin 4)} (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeP σ U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      AgreeP σ (Mpow hh m k inN log U l) (Mpow hh m' k' inN log U' l) y y' R
  | 0, _, _, _, _, _, hA => hA
  | l + 1, hl, hl', y, y', R, hA =>
    Mcfg_agreeP hh inN log (by omega) (by omega)
      (Mpow_agreeP inN log U U' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') _ hA) le_rfl

end Averages

section Transports

/-- **The transports `𝐔(y, x)` of configurations agreeing along `σ` agree**, for `σ = 1` or if the paths from `y` are close
to one another. -/
lemma trans_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (hA : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 4 * hh + 1 ≤ R) (hg : σ = 1 ∨ GoodAt V y hh)
    (x : Pts hh) : RelativeAverage.trans V' y' hh ((dirP σ).ptsP x) = RelativeAverage.trans V y hh x := by
  rcases hg with rfl | hg
  · exact trans_agree (V := V) (V' := V') hA hh hR x
  · refine (trans_agree hA.toOn hh hR _).trans ?_
    have h1 := (dirP σ).trans_config_of_goodAt 0 y V hh x hg
    rwa [add_zero] at h1

/-- **The products of transports along the levels agree along `σ`** when the transports of every level do, at the points of the
block of the radius `B/2`. -/
lemma WB_congrP (σ : Equiv.Perm (Fin 4)) (hh : ℕ) {nn nn' : ℕ → ℕ} [∀ l, NeZero (nn l)] [∀ l, NeZero (nn' l)]
    (base : ∀ l, Site (nn l)) (base' : ∀ l, Site (nn' l)) (V : ∀ l, Config N (nn l)) (V' : ∀ l, Config N (nn' l)) (B : ℤ) :
    ∀ (l : ℕ) (y : Fin 4 → ℤ) (p : Fin l → Pts hh), BoxGeometry.Lat (Lz hh) l y → (∀ i, 2 * |y i| + Lz hh ^ l ≤ B) →
      (∀ l' < l, ∀ z : Fin 4 → ℤ, BoxGeometry.Lat (Lz hh) l' z → (∀ i, 2 * |z i| < B) → ∀ x,
        RelativeAverage.trans (V' l') (img hh (base' l') l' (z ∘ σ.symm)) hh ((dirP σ).ptsP x) =
          RelativeAverage.trans (V l') (img hh (base l') l' z) hh x) →
      WB hh nn' base' V' l (y ∘ σ.symm) (fun i => (dirP σ).ptsP (p i)) = WB hh nn base V l y p
  | 0, _, _, _, _, _ => rfl
  | l + 1, y, p, hyL, hy, hT => by
    have hL : (0 : ℤ) < Lz hh := Lz_pos hh
    have hLl : (0 : ℤ) < Lz hh ^ l := pow_pos hL l
    have hyl : BoxGeometry.Lat (Lz hh) l y := fun i => (pow_dvd_pow _ (Nat.le_succ l)).trans (hyL i)
    have e : y ∘ σ.symm + Lz hh ^ l • offP hh ((dirP σ).ptsP (p 0)) = (y + Lz hh ^ l • offP hh (p 0)) ∘ σ.symm := by
      rw [SignedPerm.offP_ptsP, dirP_intP]; rfl
    have ih := WB_congrP σ hh base base' V V' B l (y + Lz hh ^ l • offP hh (p 0)) (Fin.tail p)
      (fun i => dvd_add (hyl i) (lat_smul (offP hh (p 0)) i)) (fun i => ?_) (fun l' hl' => hT l' (by omega))
    · simp only [WB]
      rw [hT l (Nat.lt_succ_self l) y hyl (fun i => by
          have := hy i; have : (0 : ℤ) < Lz hh ^ (l + 1) := by positivity
          omega) (p 0), e]
      exact congrArg _ ih
    · have hyi := hy i
      have ho := abs_offP_le hh (p 0) i
      have hb : |(y + Lz hh ^ l • offP hh (p 0)) i| ≤ |y i| + Lz hh ^ l * hh := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hLl]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ho hLl.le) _
      have hpow : Lz hh ^ (l + 1) = 2 * (Lz hh ^ l * hh) + Lz hh ^ l := by
        rw [pow_succ]; unfold Lz; ring
      rw [hpow] at hyi
      linarith only [hyi, hb]

/-- The fine site below a shifted site. -/
lemma upN_ofs_Lz (hh m k : ℕ) : ∀ l, l ≤ k → ∀ (y : Site (nn hh m k l)) (v : Fin 4 → ℤ),
    upN hh m k l (ofs y v) = ofs (upN hh m k l y) (fun i => Lz hh ^ l * v i)
  | 0, _, y, v => by simp [upN]
  | l + 1, hl, y, v => by
    simp only [upN]
    rw [up_ofs hh m k l (by omega), upN_ofs_Lz hh m k l (by omega)]
    congr 1
    funext i
    rw [pow_succ]; ring

/-- **The transports from the point `x` do not depend on the first path at the levels `l < J`** at which `x` is a point of the
lattice `T^{(l)}`, and the loops of the bonds from `x` lie in the domain of the logarithm there. -/
def LevGood (hh m k : ℕ) (U : Config N (nn hh m k 0)) (x : Site (nn hh m k 0)) (J : ℕ) : Prop :=
  ∀ l < J, ∀ w : Site (nn hh m k l), upN hh m k l w = x →
    GoodAt (Mpow hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l) w hh ∧
      ∀ κ, LoopsGood (Mpow hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l) w κ hh

lemma LevGood.mono {hh m k : ℕ} {U : Config N (nn hh m k 0)} {x : Site (nn hh m k 0)} {J J' : ℕ} (h : LevGood hh m k U x J)
    (hJ : J' ≤ J) : LevGood hh m k U x J' := fun l hl => h l (hl.trans_le hJ)

/-- **The transports from a point of the level `j` agree along `σ`.** -/
lemma WB_Mpow_agreeP {σ : Equiv.Perm (Fin 4)} (hh m k m' k' : ℕ) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) (c c' : Fin 4 → ℤ) (j : ℕ) (hj : j ≤ k) (hj' : j ≤ k') (p p' : Fin j → Pts hh)
    (hp : p' = fun i => (dirP σ).ptsP (p i)) {y : Site (nn hh m k 0)} {y' : Site (nn hh m' k' 0)}
    (hy : baseOf hh m k c j 0 = y) (hy' : baseOf hh m' k' c' j 0 = y') (hA : AgreeP σ U U' y y' (radW hh j))
    (hg : σ = 1 ∨ ∀ z : Fin 4 → ℤ, (∀ i, 2 * |z i| < Lz hh ^ j) → LevGood hh m k U (ofs y z) j) :
    WB hh (nn hh m' k') (baseOf hh m' k' c' j) (fun l => Mpow hh m' k' (fun _ => True) (fun W => LogM (W : Mat)) U' l) j 0 p' =
      WB hh (nn hh m k) (baseOf hh m k c j) (fun l => Mpow hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l) j 0 p := by
  subst hp
  have hL : (0 : ℤ) < Lz hh := Lz_pos hh
  refine WB_congrP σ hh _ _ _ _ (Lz hh ^ j) j 0 _ (fun i => dvd_zero _) (fun i => by simp) (fun l hl z hzL hz x => ?_)
  -- the agreement at the level `l`
  have hrad : radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1) ≤ radW hh j :=
    Finset.le_sup (f := fun l => radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)) (Finset.mem_range.2 hl)
  have hAl := Mpow_agreeP hh (fun _ => True) (fun W => LogM (W : Mat)) U U' l (by omega) (by omega) (baseOf hh m k c j l)
    (baseOf hh m' k' c' j l) ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)
    (by rw [upN_baseOf hh m k c j hj l hl.le, upN_baseOf hh m' k' c' j hj' l hl.le, hy, hy']; exact hA.mono hrad)
  -- the coarse offset of `z` is at most `L^{j-l}`
  have hq : ∀ i, |qt hh l z i| ≤ Lz hh ^ (j - l) := fun i => by
    refine abs_ediv_le (pow_pos hL l) ?_
    rw [← pow_add, show l + (j - l) = j by omega]
    have := hz i
    have := abs_nonneg (z i)
    omega
  have e : (((2 * hh + 1) ^ (j - l) + 4 * hh + 1 : ℕ) : ℤ) = Lz hh ^ (j - l) + (4 * hh + 1 : ℕ) := by
    unfold Lz; push_cast; ring
  unfold img
  refine trans_agreeP (hAl.shift (qt hh l z) (4 * hh + 1) fun i => by have := hq i; rw [e]; omega) hh le_rfl
    (hg.imp id fun hg => (hg z hz l hl _ ?_).1) x
  -- the fine site of the point
  rw [upN_ofs_Lz hh m k l (by omega), upN_baseOf hh m k c j hj l hl.le, hy]
  exact congrArg _ (qt_spec hzL).symm

/-- The digits of a permuted offset. -/
lemma ptEquiv_symm_perm (σ : Equiv.Perm (Fin 4)) (hh j : ℕ) (o o' : Fin 4 → Fin ((2 * hh + 1) ^ j)) (ho : ∀ i, o' (σ i) = o i) :
    (ptEquiv hh j).symm o' = fun i => (dirP σ).ptsP ((ptEquiv hh j).symm o i) := by
  rw [Equiv.symm_apply_eq]
  funext ν
  obtain ⟨i, rfl⟩ := σ.surjective ν
  rw [ho]
  apply Fin.ext
  rw [ptEquiv_val]
  conv_lhs => rw [← (ptEquiv hh j).apply_symm_apply o, ptEquiv_val]
  refine Finset.sum_congr rfl fun l _ => ?_
  show _ = ((((ptEquiv hh j).symm o (Fin.rev l)) (σ.symm (σ i)) : Fin (2 * hh + 1)) : ℕ) * _
  rw [Equiv.symm_apply_apply]

/-- The condition `LevGood` for the configurations of a sequence. -/
abbrev SGood (S : Lattices.SeqDom) (U : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) (J : ℕ) : Prop :=
  LevGood (SequenceAverages.hS S) S.mT S.k U x J

/-- **The transports `W(y, x)` of the averages of two sequences with the same `L` agree along `σ`** at points of the same level
`j` and sites `x, x'` with corresponding offsets. -/
theorem Wlev_agreeP {σ : Equiv.Perm (Fin 4)} (S S' : Lattices.SeqDom) (hL : S'.L = S.L) (U : Config N (SequenceAverages.N0 S))
    (U' : Config N (SequenceAverages.N0 S')) (j : ℕ) (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    {y x : Site (SequenceAverages.N0 S)} {y' x' : Site (SequenceAverages.N0 S')}
    (hlat : Blocks.InLat S.L j y) (hlat' : Blocks.InLat S'.L j y')
    (hx : ∀ ν, (x' (σ ν) - y' (σ ν)).valMinAbs = (x ν - y ν).valMinAbs)
    (hA : AgreeP σ U U' y y' (radW (SequenceAverages.hS S) j))
    (hg : σ = 1 ∨ ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ (half S.L j : ℤ)) → SGood S U (ofs y z) j) :
    SFBounds.Wlev S' U' j y' hlat' x' = SFBounds.Wlev S U j y hlat x := by
  rcases S' with ⟨L', hodd', h3', k', mT', h1', mM', hmM', R', hR1', Ω', hΩ0', hΩs', hΩt', hcub', hsep'⟩
  dsimp only at hL
  subst hL
  unfold SFBounds.Wlev
  exact WB_Mpow_agreeP (SequenceAverages.hS S) S.mT S.k mT' k' U U' _ _ j hj hj' _ _
    (ptEquiv_symm_perm σ _ j _ _ fun i => by
      apply Fin.ext
      simp only [SmallFieldBlocks.psi, hx i]
      rfl)
    (SFBounds.baseOf_zero S hlat) (SFBounds.baseOf_zero _ hlat') hA
    (hg.imp id fun hg z hz => hg z fun i => by
      have h1 := hz i
      have h2 : 2 * half S.L j + 1 = S.L ^ j := two_half_add_one S.L_odd _
      have h3 : Lz (SequenceAverages.hS S) ^ j = ((S.L ^ j : ℕ) : ℤ) := by
        rw [Lz_nat, ← SequenceAverages.L_eq S]; push_cast; rfl
      rw [h3] at h1
      omega)

/-- **The transports `W_𝐔(y, x)` of the fine models of two sequences with the same `L` agree along `σ`** at points of the same
scale with sites of corresponding offsets. -/
theorem Wf_agreeP {σ : Equiv.Perm (Fin 4)} (S S' : Lattices.SeqDom) (hL : S'.L = S.L) (U : Config N (SequenceAverages.N0 S))
    (U' : Config N (SequenceAverages.N0 S')) {y x : Site (SequenceAverages.N0 S)}
    {y' x' : Site (SequenceAverages.N0 S')} (hsc : S'.toDomSeq.sc y' = S.toDomSeq.sc y)
    (hj : S.toDomSeq.sc y ≤ S.k) (hj' : S.toDomSeq.sc y ≤ S'.k)
    (hlat : Blocks.InLat S.L (S.toDomSeq.sc y) y) (hlat' : Blocks.InLat S'.L (S'.toDomSeq.sc y') y')
    (hx : ∀ ν, (x' (σ ν) - y' (σ ν)).valMinAbs = (x ν - y ν).valMinAbs)
    (hA : AgreeP σ U U' y y' (radW (SequenceAverages.hS S) (S.toDomSeq.sc y)))
    (hg : σ = 1 ∨ ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ (half S.L (S.toDomSeq.sc y) : ℤ)) →
      SGood S U (ofs y z) (S.toDomSeq.sc y)) :
    SFBounds.Wf S' U' y' x' = SFBounds.Wf S U y x := by
  unfold SFBounds.Wf
  rw [dite_eq_left_of_eq_true (eq_true hlat), dite_eq_left_of_eq_true (eq_true hlat')]
  have key : ∀ j' (e : j' = S.toDomSeq.sc y) (hl : Blocks.InLat S'.L j' y'),
      SFBounds.Wlev S' U' j' y' hl x' = SFBounds.Wlev S U (S.toDomSeq.sc y) y hlat x := by
    intro j' e hl
    subst e
    exact Wlev_agreeP S S' hL U U' _ hj hj' hlat hl hx hA hg
  exact key _ hsc hlat'

end Transports

section Operators

/-- **The covariant Laplacian at matching sites along `σ`.** -/
lemma lap_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ) {U : Config N n} {U' : Config N n'} {x : Site n}
    {x' : Site n'} (hU : AgreeP σ U U' x x' 1) {f : Site n → Mat} {f' : Site n' → Mat}
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f' (ofs x' (v ∘ σ.symm)) = f (ofs x v)) :
    Ds1 a U' (D0 a U' f') x' = Ds1 a U (D0 a U f) x := by
  unfold Ds1
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
  have hp : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
  have hm : ∀ i, |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
  have hz : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  have hU0 : U' (σ μ) x' = U μ x := by have := hU 0 (fun i => by simp) μ; rwa [hz, ofs_zero, ofs_zero] at this
  have hf0 : f' x' = f x := by have := hf 0 h0; rwa [hz, ofs_zero, ofs_zero] at this
  have hUm := hU _ (fun i => by have := hm i; omega) μ
  have hfp := hf _ hp
  have hfm := hf _ hm
  rw [single_comp_symm] at hUm hfp hfm
  simp only [Dbw, D0, Dfw, Config.val, Bool.false_eq_true, ite_false, sub_add_cancel]
  rw [sub_unit_eq_ofs x μ, sub_unit_eq_ofs x' (σ μ), add_unit_eq_ofs x μ, add_unit_eq_ofs x' (σ μ),
    hUm, hU0, hf0, hfp, hfm]

/-- **The sites of a block have the scale of its centre.** -/
lemma sc_ofs_bc {n : ℕ} [NeZero n] (D : DomSeq n) (x : Site n) (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ (half D.L (D.sc x) : ℤ)) :
    D.sc (ofs (bc D x) w) = D.sc x := by
  have hh : 2 * half D.L (D.sc x) + 1 = D.L ^ D.sc x := two_half_add_one D.L_odd _
  have hlat : InLat D.L (D.sc x) (bc D x) := by have := inLat_bc (S := D) x; rwa [sc_bc] at this
  have ho : (fun i => (w i + half D.L (D.sc x)).toNat) ∈ DiscretePoincare.box 4 (D.L ^ D.sc x) :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (by have := abs_le.1 (hw i); omega)
  have h1 := phi_mem (S := D) (D.sc x) (D.sc_le x) hlat ho
  have e : phi D (D.sc x) (bc D x) (fun i => (w i + half D.L (D.sc x)).toNat) = ofs (bc D x) w := by
    funext i
    have h2 := abs_le.1 (hw i)
    have h3 : (((w i + half D.L (D.sc x)).toNat : ℕ) : ℤ) - (half D.L (D.sc x) : ℤ) = w i := by omega
    show bc D x i + ((((w i + half D.L (D.sc x)).toNat : ℕ) : ℤ) - half D.L (D.sc x) : ℤ) = bc D x i + ((w i : ℤ) : ZMod n)
    rw [h3]
  rw [e] at h1
  have h4 : bc D (ofs (bc D x) w) = bc D x := (fiber_eq D x _).2 (by rw [sc_bc]; exact (Finset.mem_filter.1 h1).2)
  rw [← sc_bc D (ofs (bc D x) w), h4, sc_bc]

/-- The sum over the offsets of a block is invariant under the permutations of the coordinates. -/
lemma sum_box_perm {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin 4)) (b : ℕ) (F : (Fin 4 → ℕ) → M) :
    ∑ o ∈ DiscretePoincare.box 4 b, F (o ∘ σ.symm) = ∑ o ∈ DiscretePoincare.box 4 b, F o := by
  refine Finset.sum_nbij' (fun o => o ∘ σ.symm) (fun o => o ∘ σ) (fun o ho => ?_) (fun o ho => ?_) (fun o _ => ?_)
    (fun o _ => ?_) fun o _ => rfl
  · exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 ho _
  · exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 ho _
  · rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- **The constraint operator at matching sites along `σ`.** -/
lemma Ncon_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] (D : DomSeq n) (D' : DomSeq n')
    (W : Site n → Site n → GLN) (W' : Site n' → Site n' → GLN) (f : Site n → Mat) (f' : Site n' → Mat) (x : Site n) (x' : Site n')
    (hL : D'.L = D.L) (hsc : D'.sc x' = D.sc x)
    (hw : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      W' (bc D' x') (ofs (bc D' x') (v ∘ σ.symm)) = W (bc D x) (ofs (bc D x) v))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      f' (ofs (bc D' x') (v ∘ σ.symm)) = f (ofs (bc D x) v))
    (hwx : W' (bc D' x') x' = W (bc D x) x) :
    Ncon D' W' f' x' = Ncon D W f x := by
  rw [WalkLocal.Ncon_eq_F, WalkLocal.Ncon_eq_F]
  unfold WalkLocal.NconF
  rw [hL, hsc, hwx]
  congr 3
  refine (sum_box_perm σ _ _).symm.trans (Finset.sum_congr rfl fun o ho => ?_)
  have hh : 2 * half D.L (D.sc x) + 1 = D.L ^ D.sc x := two_half_add_one D.L_odd _
  have hb : ∀ i, |((fun ν => ((o ν : ℤ) - half D.L (D.sc x) : ℤ)) : Fin 4 → ℤ) i| ≤ (half D.L (D.sc x) : ℤ) := by
    intro i
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ho i)
    rw [abs_le]
    constructor <;> push_cast <;> omega
  exact (congrArg₂ (fun A B => Ad A B) (hw _ hb) (hf _ hb))

/-- **`Δ'_𝖺(𝐔)` at matching sites of two tori along `σ`.** -/
theorem DeltaS_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] (D : DomSeq n) (D' : DomSeq n') (U : Config N n)
    (U' : Config N n') (W : Site n → Site n → GLN) (W' : Site n' → Site n' → GLN) (f : Site n → Mat)
    (f' : Site n' → Mat) (x : Site n) (x' : Site n') (hU : AgreeP σ U U' x x' 1)
    (hf1 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f' (ofs x' (v ∘ σ.symm)) = f (ofs x v))
    (hL : D'.L = D.L) (hsc : D'.sc x' = D.sc x)
    (hw : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      W' (bc D' x') (ofs (bc D' x') (v ∘ σ.symm)) = W (bc D x) (ofs (bc D x) v))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      f' (ofs (bc D' x') (v ∘ σ.symm)) = f (ofs (bc D x) v))
    (hwx : W' (bc D' x') x' = W (bc D x) x) :
    DeltaS D' U' W' f' x' = DeltaS D U W f x := by
  have e1 := congrFun (DeltaS_eq D U W f) x
  have e2 := congrFun (DeltaS_eq D' U' W' f') x'
  rw [e1, e2, Pi.add_apply, Pi.add_apply, Ds1L_apply, Ds1L_apply, D0L_apply, D0L_apply,
    lap_agreeP a1 hU hf1, Ncon_agreeP D D' W W' f f' x x' hL hsc hw hf hwx]

end Operators

/-- The radii of the boxes are monotone in the radius and in the level. -/
lemma radL_mono₂ (hh : ℕ) {l l' : ℕ} (hl : l ≤ l') {R R' : ℕ} (hR : R ≤ R') : radL hh l R ≤ radL hh l' R' := by
  have mono : ∀ l {R R' : ℕ}, R ≤ R' → radL hh l R ≤ radL hh l R' := by
    intro l
    induction l with
    | zero => exact fun h => h
    | succ l ih => exact fun h => ih (by have := Nat.mul_le_mul_left (2 * hh + 1) h; omega)
  induction hl with
  | refl => exact mono l hR
  | step _ ih =>
    refine ih.trans (mono _ ?_)
    have h : R' ≤ (2 * hh + 1) * R' := Nat.le_mul_of_pos_left R' (by omega)
    omega

/-- The radius of the boxes which the averages of a level `l < j` read lies below the radius of the transports of the level `j`. -/
lemma radL_le_radW (hh : ℕ) {l j : ℕ} (hl : l < j) : radL hh l (4 * hh + 1) ≤ radW hh j := by
  exact (radL_mono₂ hh le_rfl (by omega)).trans
    (Finset.le_sup (f := fun l => radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)) (Finset.mem_range.2 hl))

/-- **The averages of `U` of the levels `l < J` are good at `x` where they read `U` in `X` only**: at every level `l < J` for which
the box about `x` of the radius which the average of the level `l` reads lies in `X`. Near the boundary of `X` nothing is asked:
a configuration of a pair on `X` is `1` outside `X`, and its averages across the boundary are not controlled. -/
def SGoodOn {N : ℕ} {S : Lattices.SeqDom} (X : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (x : Site (SequenceAverages.N0 S)) (J : ℕ) : Prop :=
  ∀ l < J, (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS S) l (4 * SequenceAverages.hS S + 1) : ℤ)) → ofs x v ∈ X) →
    ∀ w : Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l),
      upN (SequenceAverages.hS S) S.mT S.k l w = x →
      RelativeAverage.GoodAt (MultiscaleAverages.Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l) w (SequenceAverages.hS S) ∧
      ∀ κ, RelativeAverage.LoopsGood (MultiscaleAverages.Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l) w κ (SequenceAverages.hS S)

lemma SGood.on {N : ℕ} {S : Lattices.SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J : ℕ} (h : SGood S U x J) : SGoodOn X U x J := fun l hl _ => h l hl

lemma SGoodOn.mono_set {N : ℕ} {S : Lattices.SeqDom} {X X₁ : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J : ℕ} (h : SGoodOn X U x J) (hX : X₁ ⊆ X) : SGoodOn X₁ U x J :=
  fun l hl hb => h l hl fun v hv => hX (hb v hv)

/-- Where the boxes lie in `X` the averages are good. -/
lemma SGoodOn.sgood {N : ℕ} {S : Lattices.SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J J' : ℕ} (h : SGoodOn X U x J') (hJ : J ≤ J')
    (hb : ∀ l < J, ∀ v : Fin 4 → ℤ,
      (∀ i, |v i| ≤ (radL (SequenceAverages.hS S) l (4 * SequenceAverages.hS S + 1) : ℤ)) → ofs x v ∈ X) : SGood S U x J :=
  fun l hl => h l (hl.trans_le hJ) (hb l hl)

end GridMaps
end CoreLean
