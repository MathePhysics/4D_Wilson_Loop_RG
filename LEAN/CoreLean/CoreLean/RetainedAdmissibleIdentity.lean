module

public import CoreLean.RetainedLandauGaugeData
public import CoreLean.SFCovariance
public import CoreLean.LevelsBridge

@[expose] public section

/-! The site factors and the averaged admissibility identity on the retained lattice. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open RelativeAverage LatticePaths RegularAverages BlockPaths
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "nextAverage[" S "]" =>
  Mcfg (hS S) (SeqDom.mT S) (SeqDom.k S) (fun _ => True) logUnit

/-- The one-step site factor \(v^{(j+1)}\) for the normalised field at scale \(j\). -/
def admissibleStepFactor (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S]) (j : ℕ)
    (V : Config N (nn (hS S) S.mT S.k j)) (y : Level[S,j + 1]) : GLN :=
  let z := embedSite[S] j y
  expMeanLog S (fun x => blockTransport t V z (hS S) x *
    (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹)

/-- The normalised field \(W^{(j)}\) and the accumulated factor \(v_j\). -/
def admissibleFactorData (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) :
    ∀ j, Config N (nn (hS S) S.mT S.k j) × (Level[S,j] → GLN)
  | 0 => (W, fun _ => 1)
  | j + 1 =>
    let previous := admissibleFactorData S t U₀ W j
    let step := admissibleStepFactor S t U₀ j previous.1
    ((nextAverage[S] j previous.1).gauge (fun y => (step y)⁻¹),
      fun y => previous.2 (embedSite[S] j y) * step y)

lemma averaged_eq_gauge_factorData (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (j : ℕ) (hj : j ≤ S.k) :
    averaged S W j = (admissibleFactorData S t U₀ W j).1.gauge
      (admissibleFactorData S t U₀ W j).2 := by
  induction j with
  | zero =>
    funext μ x
    simp [averaged, Mpow, admissibleFactorData, Config.gauge]
  | succ j ih =>
    have hlt : j < S.k := by omega
    change nextAverage[S] j (averaged S W j) = _
    rw [ih (Nat.le_of_lt hlt), SFCov.Mcfg_gauge _ _ _ _ hlt]
    funext μ x
    simp only [admissibleFactorData, Config.gauge, Function.comp_apply]
    group

/-- For mean transport, these bounds place the conjugated family in the
ordinary covariance domain. The increasing-coordinate transport is covariant
for every transformation. -/
def BlockTransportGaugeDomain (t : TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (g : Site n → GLN) (z : Site n) (h : ℕ) : Prop :=
  match t with
  | .axial => True
  | .mean => (∀ X : Mat, ‖Ad (g z) X‖ ≤ 2 * ‖X‖) ∧
    ∀ x i, ‖expsG V z h x i‖ ≤ 1 / 1024

lemma blockTransport_gauge (t : TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (g : Site n → GLN) (z : Site n) (h : ℕ) (x : Pts h)
    (hDomain : BlockTransportGaugeDomain t V g z h) :
    blockTransport t (V.gauge g) z h x =
      g z * blockTransport t V z h x * (g (ofs z (offP h x)))⁻¹ := by
  cases t with
  | axial => exact holG_gauge V g z h x (suppOrd h x)
  | mean => exact trans_gauge V g z h x hDomain.1 (hDomain.2 x)

/-- The two uses of transport covariance for the identity, at a single centre. -/
def AdmissibleTransportDomain (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) (y : Level[S,j + 1]) : Prop :=
  let z := embedSite[S] j y
  BlockTransportGaugeDomain t (averaged S W j) (u ∘ liftSite[S] j) z (hS S) ∧
    BlockTransportGaugeDomain t (admissibleFactorData S t U₀ W j).1
      (admissibleFactorData S t U₀ W j).2 z (hS S)

def BlockTransportCovariant (t : TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (g : Site n → GLN) (z : Site n) (h : ℕ) : Prop :=
  ∀ x, blockTransport t (V.gauge g) z h x =
    g z * blockTransport t V z h x * (g (ofs z (offP h x)))⁻¹

def AdmissibleTransportCovariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) (y : Level[S,j + 1]) : Prop :=
  let z := embedSite[S] j y
  BlockTransportCovariant t (averaged S W j) (u ∘ liftSite[S] j) z (hS S) ∧
    BlockTransportCovariant t (admissibleFactorData S t U₀ W j).1
      (admissibleFactorData S t U₀ W j).2 z (hS S)

lemma admissibleTransportCovariant_of_domain (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) (y : Level[S,j + 1])
    (hDomain : AdmissibleTransportDomain S t U₀ W u j y) :
    AdmissibleTransportCovariant S t U₀ W u j y :=
  ⟨fun x => blockTransport_gauge t _ _ _ _ x hDomain.1,
    fun x => blockTransport_gauge t _ _ _ _ x hDomain.2⟩

/-- The axial equations determine the transformation at each child site
from its value at the centre. -/
theorem axialGauge_chainRecursion_of_covariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (x : Pts (hS S))
    (hCov : BlockTransportCovariant t (averaged S W j) (u ∘ liftSite[S] j)
      (embedSite[S] j y) (hS S))
    (hAx : blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x) :
    u (liftSite[S] j (ofs (embedSite[S] j y) (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ *
        u (liftSite[S] (j + 1) y) * blockTransport t (averaged S W j) (embedSite[S] j y) (hS S) x := by
  have he : averaged S (W.gauge u) j = (averaged S W j).gauge (u ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ W u j (Nat.le_of_lt hj)
  rw [he, hCov x] at hAx
  rw [← hAx]
  simp only [Function.comp_apply, SFCov.ups]
  group

theorem axialGauge_chainRecursion (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (x : Pts (hS S))
    (hDomain : BlockTransportGaugeDomain t (averaged S W j) (u ∘ liftSite[S] j)
      (embedSite[S] j y) (hS S))
    (hAx : blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x) :
    u (liftSite[S] j (ofs (embedSite[S] j y) (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ *
        u (liftSite[S] (j + 1) y) * blockTransport t (averaged S W j) (embedSite[S] j y) (hS S) x :=
  axialGauge_chainRecursion_of_covariant S t U₀ W u hj y x
    (fun i => blockTransport_gauge t _ _ _ _ i hDomain) hAx

/-- The cancellation in one block of the averaged gauge transformation.
The lower-level identities are supplied by induction on the blocks of the chain. -/
lemma averagedGauge_factorData_succ_of_covariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) (hj : j < S.k) (y : Level[S,j + 1])
    (hCovariant : AdmissibleTransportCovariant S t U₀ W u j y)
    (hAx : ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)
    (hc : averagedGauge S t U₀ u j (embedSite[S] j y) =
      u (liftSite[S] j (embedSite[S] j y)) * (admissibleFactorData S t U₀ W j).2 (embedSite[S] j y))
    (hx : ∀ x : Pts (hS S),
      let w := ofs (embedSite[S] j y) (offP (hS S) x)
      averagedGauge S t U₀ u j w = u (liftSite[S] j w) * (admissibleFactorData S t U₀ W j).2 w) :
    averagedGauge S t U₀ u (j + 1) y =
      u (liftSite[S] (j + 1) y) * (admissibleFactorData S t U₀ W (j + 1)).2 y := by
  let z := embedSite[S] j y
  let F := admissibleFactorData S t U₀ W j
  let g := u ∘ liftSite[S] j
  let T₀ := blockTransport t (averaged S U₀ j) z (hS S)
  let T := blockTransport t F.1 z (hS S)
  let v := averagedGauge S t U₀ u j
  have hCov : ∀ x : Pts (hS S),
      T₀ x = (g z * F.2 z) * T x * (g (ofs z (offP (hS S) x)) * F.2 (ofs z (offP (hS S) x)))⁻¹ := by
    intro x
    have he : averaged S (W.gauge u) j = (averaged S W j).gauge g :=
      SFCov.Mpow_gauge _ _ _ W u j (Nat.le_of_lt hj)
    have hg := hCovariant.1 x
    have hv := hCovariant.2 x
    specialize hAx x
    change blockTransport t (averaged S (W.gauge u) j) z (hS S) x = T₀ x at hAx
    change blockTransport t ((admissibleFactorData S t U₀ W j).1.gauge
      (admissibleFactorData S t U₀ W j).2) z (hS S) x = _ at hv
    rw [← averaged_eq_gauge_factorData S t U₀ W j (Nat.le_of_lt hj)] at hv
    rw [he, hg, hv] at hAx
    change g z * (F.2 z * T x * (F.2 (ofs z (offP (hS S) x)))⁻¹) *
      (g (ofs z (offP (hS S) x)))⁻¹ = T₀ x at hAx
    rw [← hAx]
    group
  have harg : ∀ x : Pts (hS S), let w := ofs z (offP (hS S) x)
      (v z)⁻¹ * T₀ x * v w * (T₀ x)⁻¹ = T x * (T₀ x)⁻¹ := by
    intro x w
    change v z = g z * F.2 z at hc
    have hw : v w = g w * F.2 w := hx x
    dsimp only [w] at hw ⊢
    rw [hc, hw, hCov x]
    group
  change v z = g z * F.2 z at hc
  change v z * expMeanLog S (fun x => _) =
    g z * (F.2 z * admissibleStepFactor S t U₀ j F.1 y)
  rw [show (fun x : Pts (hS S) =>
      (v z)⁻¹ * T₀ x * v (ofs z (offP (hS S) x)) * (T₀ x)⁻¹) =
      (fun x => T x * (T₀ x)⁻¹) from funext harg, ← mul_assoc, ← hc]
  rfl

lemma averagedGauge_factorData_succ (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) (hj : j < S.k) (y : Level[S,j + 1])
    (hDomain : AdmissibleTransportDomain S t U₀ W u j y)
    (hAx : ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)
    (hc : averagedGauge S t U₀ u j (embedSite[S] j y) =
      u (liftSite[S] j (embedSite[S] j y)) * (admissibleFactorData S t U₀ W j).2 (embedSite[S] j y))
    (hx : ∀ x : Pts (hS S),
      let w := ofs (embedSite[S] j y) (offP (hS S) x)
      averagedGauge S t U₀ u j w = u (liftSite[S] j w) * (admissibleFactorData S t U₀ W j).2 w) :
    averagedGauge S t U₀ u (j + 1) y =
      u (liftSite[S] (j + 1) y) * (admissibleFactorData S t U₀ W (j + 1)).2 y :=
  averagedGauge_factorData_succ_of_covariant S t U₀ W u j hj y
    (admissibleTransportCovariant_of_domain S t U₀ W u j y hDomain) hAx hc hx

private lemma nn_eq (S : SeqDom) (j : ℕ) :
    nn (hS S) S.mT S.k j = 2 * S.L ^ (S.mT + (S.k - j)) := by
  rw [MultiscaleAverages.nn, ← L_eq]

private lemma eta_sub (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    eta S.L (S.k - j) = sp S.L S.k j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have hPow : (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ j * (S.L : ℝ) ^ (S.k - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [sp, eta]
  rw [hPow]
  field_simp

lemma levelPoint_apply (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) (ν : Fin 4) :
    levelPoint S j x ν =
      ((((x ν).val : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  simp only [levelPoint, Lattices.emb, eta_sub S hj]

lemma levelPoint_mem_lattice (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    levelPoint S j x ∈ S.TL j := by
  intro ν
  exact ⟨(x ν).val, by rw [levelPoint_apply S hj]; push_cast; rfl⟩

/-- The physical site of an integer lattice lift is independent of the chosen representative. -/
lemma levelPoint_intCast (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Fin 4 → ℤ) :
    levelPoint S j (fun ν => (x ν : ZMod (nn (hS S) S.mT S.k j))) =
      fun ν => ((((x ν : ℤ) : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  funext ν
  rw [levelPoint_apply S hj, ← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul]
  rw [← Int.cast_natCast, ← Int.cast_sub]
  have hp : ellT S.L S.mT = (nn (hS S) S.mT S.k j : ℝ) * sp S.L S.k j := by
    rw [nn_eq]
    exact ellT_eq S.Lpos hj
  rw [coe_mul_eq_zero_iff (Lattices.sp_pos S.Lpos j) hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp

private lemma sp_succ (S : SeqDom) (j : ℕ) :
    sp S.L S.k (j + 1) = (S.L : ℝ) * sp S.L S.k j := by
  unfold sp
  rw [pow_succ]
  ring

lemma levelPoint_up (S : SeqDom) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) :
    levelPoint S j (embedSite[S] j y) = levelPoint S (j + 1) y := by
  have hy : (fun ν => ((((y ν).val : ℕ) : ℤ) : ZMod (nn (hS S) S.mT S.k (j + 1)))) = y := by
    funext ν
    simp
  calc
    _ = levelPoint S j (embedSite[S] j
          (fun ν => ((((y ν).val : ℕ) : ℤ) : ZMod (nn (hS S) S.mT S.k (j + 1))))) := by rw [hy]
    _ = _ := by
      rw [LevelsBridge.up_intCast _ _ _ _ hj]
      have hCast : (fun ν => (((2 * hS S + 1 : ℕ) : ℤ) * ((y ν).val : ℤ) :
          ZMod (nn (hS S) S.mT S.k j))) =
        fun ν => ((((2 * hS S + 1 : ℕ) : ℤ) * ((y ν).val : ℤ) : ℤ) :
          ZMod (nn (hS S) S.mT S.k j)) := by
        funext ν
        simp only [Int.cast_mul]
      rw [hCast]
      rw [levelPoint_intCast S (Nat.le_of_lt hj)
        (fun ν => (((2 * hS S + 1 : ℕ) : ℤ) * ((y ν).val : ℤ)))]
      funext ν
      rw [levelPoint_apply S (Nat.succ_le_of_lt hj), sp_succ]
      have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
      push_cast
      rw [← hL]
      congr 1
      ring

lemma levelPoint_ofs (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (y : Level[S,j]) (d : Fin 4 → ℤ) :
    levelPoint S j (ofs y d) =
      levelPoint S j y + fun ν => ((((d ν : ℤ) : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hy : ofs y d = fun ν => ((((y ν).val : ℤ) + d ν : ℤ) : ZMod (nn (hS S) S.mT S.k j)) := by
    funext ν
    simp [ofs]
  rw [hy, levelPoint_intCast S hj]
  funext ν
  rw [Pi.add_apply, levelPoint_apply S hj, Int.cast_add, Int.cast_natCast, add_mul, AddCircle.coe_add]

lemma child_mem_parent_cell (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S,j + 1]) (d : Fin 4 → ℤ) (hd : AxialReference.InM (hS S) d) :
    levelPoint S j (ofs (embedSite[S] j y) d) ∈ Δ S.L S.k S.mT (j + 1) (levelPoint S (j + 1) y) := by
  rw [levelPoint_ofs S (Nat.le_of_lt hj), levelPoint_up S hj, Δ, mem_cell]
  have ha : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
  simp only [add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg
    (div_nonneg (Lattices.sp_pos S.Lpos (j + 1)).le (by norm_num))).2 fun ν => ?_
  have hD : |(d ν : ℝ)| ≤ (hS S : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast (hd ν).1, by exact_mod_cast (hd ν).2⟩
  refine (norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos ha, sp_succ, hL]
  nlinarith

lemma child_cell_subset (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (y : Level[S,j + 1]) (d : Fin 4 → ℤ) (hd : AxialReference.InM (hS S) d) :
    Δ S.L S.k S.mT j (levelPoint S j (ofs (embedSite[S] j y) d)) ⊆
      Δ S.L S.k S.mT (j + 1) (levelPoint S (j + 1) y) :=
  S.Δ_subset_succ (Nat.succ_le_of_lt hj)
    (levelPoint_mem_lattice S (Nat.le_of_lt hj) _) (levelPoint_mem_lattice S (Nat.succ_le_of_lt hj) _)
    (child_mem_parent_cell S hj y d hd)

lemma levelPoint_crd (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL j) :
    levelPoint S j (crd S j y) = y := by
  have hfine := SFBounds.T_zero_of_mem S hy
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 S) S.Lpos (N0_eq S)] at hfine
  obtain ⟨x, rfl⟩ := hfine
  have hlat := (inLat_iff S.Lpos (N0_eq S) x).2 hy
  have hNF := SFBounds.NF_eq_mul S hj
  have hL : 0 < S.L ^ j := pow_pos S.Lpos _
  have hinj := emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT)
    S.Lpos (N0_eq S)
  funext ν
  obtain ⟨q, hq⟩ := SFBounds.dvd_val_of_isMul
    (by rw [hNF]; exact dvd_mul_right _ _) (hlat ν)
  have hqLt : q < nn (hS S) S.mT S.k j := by
    have hv := (x ν).val_lt
    rw [hq, hNF] at hv
    exact lt_of_mul_lt_mul_left hv (Nat.zero_le _)
  rw [levelPoint_apply S hj]
  simp only [crd, Function.leftInverse_invFun hinj x, hq, Nat.mul_div_cancel_left _ hL,
    ZMod.val_natCast_of_lt hqLt, Lattices.emb, sp]
  congr 1
  push_cast
  ring

lemma levelPoint_ups (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    levelPoint S 0 (liftSite[S] j x) = levelPoint S j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [SFCov.ups, ih (Nat.le_of_succ_le hj), levelPoint_up S (Nat.lt_of_succ_le hj)]

lemma ups_crd (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL j) :
    liftSite[S] j (crd S j y) = crd S 0 y := by
  have he := levelPoint_ups S hj (crd S j y)
  rw [levelPoint_crd S hj hy] at he
  change Lattices.emb S.L S.k S.mT (liftSite[S] j (crd S j y)) = y at he
  have hc := congrArg (crd S 0) he
  rwa [crd_zero_emb] at hc

/-- The averaged-gauge identity for every subblock of a determining block. -/
lemma averagedGauge_factorData_onBlock_of_covariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (y : BPt S)
    (hAx : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy y.val →
      ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j z) (hS S) x =
        blockTransport t (averaged S U₀ j) (embedSite[S] j z) (hS S) x)
    (hDomain : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy y.val → AdmissibleTransportCovariant S t U₀ W u j z)
    (n : ℕ) (hn : n ≤ y.val.1) (z : Level[S,n])
    (hCell : Δ S.L S.k S.mT n (levelPoint S n z) ⊆ Δ S.L S.k S.mT y.val.1 y.val.2) :
    averagedGauge S t U₀ u n z =
      u (liftSite[S] n z) * (admissibleFactorData S t U₀ W n).2 z := by
  induction n with
  | zero => simp [averagedGauge, SFCov.ups, admissibleFactorData]
  | succ j ih =>
    have hlt : j < y.val.1 := Nat.lt_of_succ_le hn
    have hj : j < S.k := hlt.trans_le y.property.1
    have hHere : levelPoint S (j + 1) z ∈ S.Δy y.val := by
      apply S.mem_Δy.mpr
      refine ⟨hCell ?_, SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S (Nat.succ_le_of_lt hj) _)⟩
      rw [Δ, mem_cell, sub_self, norm_zero]
      exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)
    apply averagedGauge_factorData_succ_of_covariant S t U₀ W u j hj z (hDomain j hlt z hHere)
      (hAx j hlt z hHere)
    · refine ih hlt.le _ ?_
      have hzero : AxialReference.InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
      simpa only [ofs_zero] using (child_cell_subset S hj z 0 hzero).trans hCell
    · intro x
      exact ih hlt.le _ ((child_cell_subset S hj z (offP (hS S) x) (offP_inM (hS S) x)).trans hCell)

lemma averagedGauge_factorData_onBlock (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (y : BPt S)
    (hAx : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy y.val →
      ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j z) (hS S) x =
        blockTransport t (averaged S U₀ j) (embedSite[S] j z) (hS S) x)
    (hDomain : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy y.val → AdmissibleTransportDomain S t U₀ W u j z)
    (n : ℕ) (hn : n ≤ y.val.1) (z : Level[S,n])
    (hCell : Δ S.L S.k S.mT n (levelPoint S n z) ⊆ Δ S.L S.k S.mT y.val.1 y.val.2) :
    averagedGauge S t U₀ u n z =
      u (liftSite[S] n z) * (admissibleFactorData S t U₀ W n).2 z :=
  averagedGauge_factorData_onBlock_of_covariant S t U₀ W u y hAx
    (fun j hj q hq => admissibleTransportCovariant_of_domain S t U₀ W u j q (hDomain j hj q hq))
    n hn z hCell

/-- The identity \(N^j_{U_0}(u)(y)=u(y)v_j(y)\) with the axial equations in this block. -/
theorem averagedGauge_eq_siteFactor_onBlock_of_covariant
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (y : BPt S)
    (hAx : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy y.val →
      ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j z) (hS S) x =
        blockTransport t (averaged S U₀ j) (embedSite[S] j z) (hS S) x)
    (hDomain : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy y.val → AdmissibleTransportCovariant S t U₀ W u j z) :
    averagedGauge S t U₀ u y.val.1 (crd S y.val.1 y.val.2) =
      u (liftSite[S] y.val.1 (crd S y.val.1 y.val.2)) *
        (admissibleFactorData S t U₀ W y.val.1).2 (crd S y.val.1 y.val.2) := by
  apply averagedGauge_factorData_onBlock_of_covariant S t U₀ W u y hAx hDomain y.val.1 le_rfl
  rw [levelPoint_crd S y.property.1 y.property.2.1.2]

theorem averagedGauge_eq_siteFactor_onBlock (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (y : BPt S)
    (hAx : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy y.val →
      ∀ x, blockTransport t (averaged S (W.gauge u) j) (embedSite[S] j z) (hS S) x =
        blockTransport t (averaged S U₀ j) (embedSite[S] j z) (hS S) x)
    (hDomain : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy y.val → AdmissibleTransportDomain S t U₀ W u j z) :
    averagedGauge S t U₀ u y.val.1 (crd S y.val.1 y.val.2) =
      u (liftSite[S] y.val.1 (crd S y.val.1 y.val.2)) *
        (admissibleFactorData S t U₀ W y.val.1).2 (crd S y.val.1 y.val.2) :=
  averagedGauge_eq_siteFactor_onBlock_of_covariant S t U₀ W u y hAx
    (fun j hj q hq => admissibleTransportCovariant_of_domain S t U₀ W u j q (hDomain j hj q hq))

/-- The identity in the axial gauge on the determining set. -/
theorem averagedGauge_eq_siteFactor (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Level[S,0] → GLN) (y : BPt S) (hAx : InAxialGauge S t U₀ (W.gauge u))
    (hDomain : ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1],
      levelPoint S (j + 1) z ∈ S.Δy y.val → AdmissibleTransportDomain S t U₀ W u j z) :
    averagedGauge S t U₀ u y.val.1 (crd S y.val.1 y.val.2) =
      u (liftSite[S] y.val.1 (crd S y.val.1 y.val.2)) *
        (admissibleFactorData S t U₀ W y.val.1).2 (crd S y.val.1 y.val.2) :=
  averagedGauge_eq_siteFactor_onBlock S t U₀ W u y (hAx y) hDomain

end

end CoreLean.RetainedGauge
