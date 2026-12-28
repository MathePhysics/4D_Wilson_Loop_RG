module

public import CoreLean.WilsonLoop.Core.SplitPotential
public import CoreLean.WilsonLoop.Core.UncutOuter
public import CoreLean.WilsonLoop.Core.WeightChangePotentials

@[expose] public section

/-!
# The potentials of the cut walks and of the walks which stay, read through a splitting

Core, `lem:component-weight`(iv), (v).

* `ActStep.cutPot_eq_of_transform`: the potentials `𝐍^c(Y)` of two pairs which are transforms of each other.
* `ActStep.isSplitPotential_cut`: they are potentials which are read through a splitting (`IsSplitPotential`).
* `ActStep.linPair_stay_eq`: the pairing of the outer field with the walks which stay is twice the difference of the potentials for one component without a neighbourhood
  and of the potentials `𝐍^c(Y)`.
* `ActStep.changePot_eq`: the potentials of the change of the weights are the differences of the pairings of the outer field with the kernels of the weights.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- The centre of a cube lies in its enlargements. -/
theorem ciSite_mem_enl {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (q : (WalkBridge.toScales T hM hR).Idx) (r : ℕ) : ciSite q ∈ WalkFamilies.enl q r := by
  refine (mem_enl_iff_vma q r _).2 fun ν => ?_
  have h1 : 0 < T.L ^ (T.mM + (q.1 : ℕ)) := pow_pos T.Lpos _
  have h2 : 0 < (r + 1) * T.L ^ (T.mM + (q.1 : ℕ)) := Nat.mul_pos (Nat.succ_pos r) h1
  rw [sub_self, ZMod.valMinAbs_zero]
  constructor
  · have : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast h2
    linarith only [this]
  · have : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast h2.le
    linarith only [this]

omit [NeZero N] in
/-- The pairing is linear in the data. -/
theorem linPair_lin {T : SeqDom} {g : CubeGrid (SequenceAverages.N0 T)} {f : LBond T → Mat} {P P₁ P₂ : Finset g.Idx → LBond T → Mat} {Y : Finset g.Idx} {a₁ a₂ : ℂ}
    (h : ∀ c, P Y c = a₁ • P₁ Y c + a₂ • P₂ Y c) : linPair f P Y = a₁ * linPair f P₁ Y + a₂ * linPair f P₂ Y := by
  unfold linPair
  rw [mul_neg, mul_neg, ← neg_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  rw [h c, mul_add, ntr_add', Matrix.mul_smul, Matrix.mul_smul, ntr_smul, ntr_smul]

omit [NeZero N] in
/-- The pairing is additive in the function. -/
theorem linPair_add_left {T : SeqDom} {g : CubeGrid (SequenceAverages.N0 T)} (f f' : LBond T → Mat) (P : Finset g.Idx → LBond T → Mat) (Y : Finset g.Idx) :
    linPair (f + f') P Y = linPair f P Y + linPair f' P Y := by
  unfold linPair
  rw [← neg_add, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  rw [Pi.add_apply, add_mul, ntr_add']

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx}

/-- **The potentials of the cut walks for two pairs which are transforms of each other.** -/
theorem cutPot_eq_of_transform (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hle : G.carrier ≤ G.complexified) {Φ Φ' : Quad (TT) N}
    {s : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hs : ∀ x, s x ∈ G.carrier) (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : A.AdmOn Y Φ) (hΦ' : A.AdmOn Y Φ')
    {W : Set (Site (SequenceAverages.N0 (TT)))} (hW : ∀ μ x, x ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → x + unit _ μ ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → IsInteriorBond (TT) W μ x)
    (hWU : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → Φ'.U ν y = (Φ.gauge s).U ν y) (hJ : JAgree (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) (Φ.gauge s) Φ')
    {f f' : LBond (TT) → Mat} (hf : ∀ c, WalkFamilies.cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f' c = Ad (s (WalkFamilies.cm c)) (f c)) :
    A.cutPot Sb comp Yc Y Φ' f' = A.cutPot Sb comp Yc Y Φ f := by
  let Φ₂ : Quad (TT) N := ⟨Φ'.U, (Φ.gauge s).K, (Φ.gauge s).ψ, (Φ.gauge s).p⟩
  have eΦ : (Φ.gauge s).EqOn Φ₂ (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) := ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨(hWU μ x (hW μ x hx hx').1.1 (hW μ x hx hx').1.2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hΦs : A.AdmOn Y (Φ.gauge s) := admissible_QGamXT_gauge hG hle hs hΦ
  have hΦ₂ : A.AdmOn Y Φ₂ := admissible_of_inter_walkZone (GridMaps.admissible_of_eqOn A.loc eΦ (hΦs.mono Set.inter_subset_left))
  have hO₂ : VOk G Φ₂ := ⟨hO'.1, fun μ ν x => by
    show Ad (s x) _ = -Ad (s x) _
    rw [hO.2 μ ν x, Ad_neg]⟩
  have hJ₂ : JAgree (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) Φ₂ Φ' := fun μ x hx => by
    obtain ⟨ν, hν⟩ := exists_ne μ
    have h1 := (hx ν hν).1
    exact (hJ μ x hx).trans (quadJ_congr_interior (Φ := Φ.gauge s) (Φ' := Φ₂) (hW μ x h1.1 h1.2.2.1) hWU rfl rfl rfl).symm
  rw [A.cutPot_eq_of_jAgree hRX hO₂ hO' hΦ₂ hΦ' rfl hJ₂ f',
    ← A.cutPot_congr (comp := comp) (Yc := Yc) hγr hSb hΦs eΦ (f := fun c => Ad (s (WalkFamilies.cm c)) (f c)) fun c hc => (hf c hc).symm]
  exact A.cutPot_gauge comp Yc hγr hSb hΦ s (fun x => hle (hs x)) hΦs

variable (Sb Y) in
/-- **The domain of the potentials of the cut walks**: the pair is admissible on `Y`, and the outer field is at most `t` there. -/
def cutDom (t : ℝ) : Set (SplitArgs N (TT)) :=
  {y | y.IsForms G ∧ A.AdmOn Y y.quad ∧ (∀ c ∉ A.outerSet Sb, y.φ c = 0) ∧ ∀ c : LBond (TT), WalkFamilies.cm c ∈ cubeSet A.cubes Y → ‖y.φ c‖ ≤ t}

/-- The bound of `lem:component-weight`(iii) of the potentials of the cut walks. -/
def cutBound (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (ℓ₀ κ t d : ℝ) : ℝ :=
  2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (countND F.RW * F.outerC (TT) CD *
    (TT).toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1)) * Real.exp (-(F.δI / 16 * (ℓ₀ - 2 * diamC (TT) F.RW))) * t) * t * Real.exp (-(κ * d))

/-- **The potentials of the cut walks are read through a splitting.** -/
theorem isSplitPotential_cut (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hle : G.carrier ≤ G.complexified) {ℓ₀ κ : ℝ}
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (WalkFamilies.cm c) x) (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM)
    {W : Set (Site (SequenceAverages.N0 (TT)))} (hW : ∀ μ x, x ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → x + unit _ μ ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → IsInteriorBond (TT) W μ x) {t : ℝ} (ht : 0 ≤ t) :
    IsSplitPotential G W (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) (A.cutDom Sb Y t) (fun y => A.cutPot Sb comp Yc Y y.quad y.φ) (A.cutBound ℓ₀ κ t (A.cubes.linSize Y)) := by
  refine ⟨fun {Pr _ _ O} hO y hy hm l₀ hl₀ => ?_, fun y hy y' hy' u hu hr => ?_, fun y hy => A.norm_cutPot_le comp Yc hγr hSb h1 h2 hκ hκM hy.2.1 hy.2.2.1 ht hy.2.2.2⟩
  · obtain ⟨w, hw, he⟩ := hy.exists_quadCoord hG hle hO (fun l hl => (hm l hl).1) hl₀
    have h3 : ∀ᶠ l in 𝓝 l₀, A.AdmOn Y (WalkFamilies.pt hG (y l₀).U (w l)) := by
      filter_upwards [he, hO.mem_nhds hl₀] with l h4 h5
      rw [h4]; exact (hm l h5).2.1
    refine (A.cutPot_analytic (Sb := Sb) (comp := comp) (Yc := Yc) hγr hSb hw (hy.φ l₀ hl₀) h3).congr ?_
    filter_upwards [he] with l h4
    rw [h4]
  · refine A.cutPot_eq_of_transform hRX hγr hSb hle hu (hy.1.vOk hG hle) (hy'.1.vOk hG hle) hy.2.1 hy'.2.1 hW hr.U (fun μ x hx => ?_) hr.φ
    rw [SplitArgs.quad_J, J_gauge]
    exact (hr.J μ x hx).trans (congrArg (Ad (u x)) (y.quad_J μ x).symm)

/-! ### The walks which stay -/

theorem outerω_X_nonempty (ι : A.outerI Sb) : (A.outerω Sb ι).X.Nonempty :=
  ⟨_, enl4_sub_X _ (A.outerω Sb ι).first_mem (ciSite_mem_enl _ _)⟩

/-- For one component without a neighbourhood all the walks are cut. -/
theorem cutK_unit (ι : A.outerI Sb) (Φ : Quad (TT) N) : A.cutK Sb (fun _ => ()) (fun _ => ∅) () ι Φ = A.outerK Sb ι Φ := by
  refine ContinuousLinearMap.ext fun f => funext fun c => ?_
  change restrBonds {c | () = ()} (A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ ∅ then _ else Set.univ) f)) c = _
  rw [ite_eq_right fun h => (outerω_X_nonempty A ι).ne_empty (Set.subset_empty_iff.1 h), restr_apply, ite_eq_left (show c ∈ {c : LBond (TT) | () = ()} from rfl)]
  refine congrFun (congrArg _ (funext fun c' => ?_)) c
  rw [restr_apply, ite_eq_left (Set.mem_univ c')]

variable {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb)) {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N}
  {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε η : ℝ}

include hb

/-- **The pairing of the outer field with the walks which stay.** -/
theorem linPair_stay_eq (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hΦ : A.AdmOn Y Φ) (f : LBond (TT) → Mat) :
    linPair f (fun Y c => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f c) Y =
      2 * (A.cutPot Sb (fun _ => ()) (fun _ => ∅) Y Φ f - A.cutPot Sb comp Yc Y Φ f) := by
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine (linPair_lin (a₁ := 2) (a₂ := -2) (P₁ := A.cutData Sb (fun _ => ()) (fun _ => ∅) Φ f) (P₂ := A.cutData Sb comp Yc Φ f) fun c => ?_).trans (by unfold cutPot; ring)
  obtain ⟨b₁, hb₁⟩ := A.cut_family comp Yc hγr hSb (comp c)
  have a1 := walkPot_hasSum (g := A.cubes) (ρ := S.L ^ n) hb A.hRM A.hsep hδ hΦ f c
  have a2 := walkPot_hasSum (g := A.cubes) (ρ := S.L ^ n) hb₁ A.hRM A.hsep hδ hΦ f c
  have a3 := walkPot_hasSum (g := A.cubes) (ρ := S.L ^ n) (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep hδ hΦ f c
  have e0 : A.cutK Sb (fun _ => ()) (fun _ => ∅) () = A.outerK Sb := funext fun ι => funext fun Φ => A.cutK_unit ι Φ
  have e1 := a3.unique ((a1.sub a2).congr_fun fun ι => eq_sub_of_add_eq' (A.cutK_add_stayK comp Yc ι.1 Φ f c))
  beta_reduce
  rw [e1, cutData, cutData, e0, smul_smul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, show (-2 : ℂ) * (1 / 2) = -1 by norm_num, one_smul, neg_one_smul, sub_eq_add_neg]

/-- **The pairing of the outer field with the kernels of the weights at a pair.** -/
theorem linPair_weightData_eq (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (f : LBond (TT) → Mat) :
    linPair f (A.weightData Sb comp Yc Ψ u f) Y =
      2 * (A.cutPot Sb (fun _ => ()) (fun _ => ∅) Y Φ f - (A.cutPot Sb comp Yc Y Φ f + A.uncutPot Sb comp Yc Y Φ Ψ u f)) := by
  refine (linPair_lin (a₁ := 1) (a₂ := -2) (P₁ := fun Y c => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f c)
    (P₂ := A.uncutData Sb comp Yc Φ Ψ u f) fun c => ?_).trans ?_
  · rw [A.weightData_eq hb hcx hε hη0 hη1 hΦ h f c, one_smul, neg_smul, sub_eq_add_neg]
  · rw [A.linPair_stay_eq hb hγr hSb hΦ f]
    unfold uncutPot
    ring

/-- The kernels of the weights are additive in the data. -/
theorem weightData_add (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η)
    (f f' : LBond (TT) → Mat) (c : LBond (TT)) :
    A.weightData Sb comp Yc Ψ u (f + f') Y c = A.weightData Sb comp Yc Ψ u f Y c + A.weightData Sb comp Yc Ψ u f' Y c := by
  have hs : ∀ f : LBond (TT) → Mat, HasSum (fun ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y} =>
      Ad (u ι.1 (WalkFamilies.cm c)) (A.stayK Sb comp Yc (comp c) ι.1 (Ψ ι.1) (fun c' => Ad (u ι.1 (WalkFamilies.cm c'))⁻¹ (f c')) c)) (A.weightData Sb comp Yc Ψ u f Y c) := fun f => by
    have h1 := walkPot_hasSum (g := A.cubes) (ρ := S.L ^ n) (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ f c
    have h2 := (A.uncut_hasSum (comp := comp) hb hcx hε hη0 hη1 h (comp c) f c).hasSum
    exact ((h1.add h2).congr_fun fun ι => by unfold uncutTerm; abel).summable.hasSum
  refine (hs (f + f')).unique (((hs f).add (hs f')).congr_fun fun ι => ?_)
  rw [← Ad_add, ← Pi.add_apply, ← map_add]
  refine congrArg (fun g => Ad (u ι.1 (WalkFamilies.cm c)) (A.stayK Sb comp Yc (comp c) ι.1 (Ψ ι.1) g c)) (funext fun c' => ?_)
  exact Ad_add _ _ _

/-- **The potentials of the change of the weights are differences** of the pairings of the outer fields with the kernels. -/
theorem changePot_eq (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η)
    (f δ : LBond (TT) → Mat) : A.changePot Sb comp Yc Y Ψ u f δ =
      1 / 2 * (linPair (f + δ) (A.weightData Sb comp Yc Ψ u (f + δ)) Y - linPair f (A.weightData Sb comp Yc Ψ u f) Y) := by
  have h1 : linPair f (A.weightData Sb comp Yc Ψ u (f + δ)) Y = linPair f (A.weightData Sb comp Yc Ψ u f) Y + linPair f (A.weightData Sb comp Yc Ψ u δ) Y :=
    (linPair_lin (a₁ := 1) (a₂ := 1) (P₁ := A.weightData Sb comp Yc Ψ u f) (P₂ := A.weightData Sb comp Yc Ψ u δ) fun c => by rw [one_smul, one_smul, A.weightData_add hb hcx hε hη0 hη1 hΦ h f δ c]).trans (by rw [one_mul, one_mul])
  unfold changePot
  rw [linPair_add_left f δ, h1]
  ring

end ActStep

end WalkFamilies

end CoreLean

end
