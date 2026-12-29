module

public import CoreLean.LAFieldRepCongr
public import CoreLean.LADomGauge
public import CoreLean.SecondEntry16
public import CoreLean.WilsonLoop.Core.CreatedInvariance

@[expose] public section

/-!
# The potentials of the terms of the operation are functions of the pair

`prop:r-potentials-pairs`(i) (Core, `BALABAN_CORE.tex`): `𝐕_𝐑(Y; q, A)` depends on the pair `(𝐔, 𝐉)` of the quadruple on `Y` only, and it is invariant under the
gauge transformations with values in `G`. The walks read the forms `K`, `ψ`, `p` of a quadruple through its second entry (`lem:second-entry`), so the form
`𝓗°(s)` is the same at two quadruples with the same configuration and the same second entry at the interior bonds. For two representatives of pairs which are
transforms of each other the forms are first exchanged at the first configuration, and then the transformation is applied (`layerPot_transform`).

* `rangedField_rep`: the form `𝓗°(s)` at two quadruples with the same configuration.
* `layerPot_transform_pair`: the potentials at two quadruples whose pairs are transforms of each other on `Y`.
* `CreatedSetting.createdPot_pair`: the potentials `𝐕_𝐑`, for the trivial transformation and arbitrary terms, and at real pairs for terms which are invariant
  at real pairs. The gauge fields of the two representatives need not correspond.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Two gauge transformations which are inverse to each other. -/
theorem quad_gauge_gauge_inv {S : SeqDom} (Φ : Quad S N) {u v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ x, v x * u x = 1) : (Φ.gauge u).gauge v = Φ := by
  have hA : ∀ x (M : Mat), Ad (v x) (Ad (u x) M) = M := fun x M => by rw [← Ad_mul, h, Ad_one]
  obtain ⟨U, K, ψ, p⟩ := Φ
  have hU : (U.gauge u).gauge v = U := by
    funext μ x
    show v x * (u x * U μ x * (u (x + unit _ μ))⁻¹) * (v (x + unit _ μ))⁻¹ = U μ x
    rw [show v x * (u x * U μ x * (u (x + unit _ μ))⁻¹) * (v (x + unit _ μ))⁻¹ = (v x * u x) * U μ x * (v (x + unit _ μ) * u (x + unit _ μ))⁻¹ by group,
      h, h, _root_.inv_one, one_mul, mul_one]
  exact congr (congr (congr (congrArg Quad.mk hU) (funext fun μ => funext fun ν => funext fun x => hA x _)) (funext fun x => hA x _))
    (funext fun μ => funext fun x => hA x _)

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The form `𝓗°(s)` at two quadruples with the same configuration** and, on the cubes of `X ∪ Z` in the zone of the walks, the same second entry at the interior
bonds. -/
theorem rangedField_rep (hmM : 3 ≤ mw) {q q' : Quad (TT) N} {g : ℝ} {A : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx}
    (hq : VOk G q) (hq' : VOk G q')
    (hadm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n (X ∪ Z)) q)
    (hadm' : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n (X ∪ Z)) q')
    (hU : q'.U = q.U) (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW) μ x → q'.J μ x = q.J μ x) (p : (scaleGrid S n).Idx → ℂ) :
    rangedField O q' g A X Z p = rangedField O q g A X Z p := by
  have hr : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q' A = rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q A := by unfold rowsQ; rw [hU]
  have key := fun 𝔟 => paramField_rep_congr (S := TT) hG hmM (mM_add_le S hj.le) (centreYc S n mw hmw' hC (gT X)) (gT Z)
    (seProper_tKH O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β))
    (seProper_tKH0 O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb _) (seProper_tKGt O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb _) a₃ a₅
    (fun c => p (Function.invFun (gctr S n) c.1)) hq hq' hU (W := (TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW) (Wa := (TT).ef ⁻¹' gset S n (X ∪ Z))
    (fun c r hq hr h => Set.subset_inter (h.trans (YSigma_gcells X Z).subset) (enl_subset_walkZone hq hr)) (YSigma_gcells X Z).subset hadm hadm' hJ 𝔟
  unfold rangedField rangedFieldOf centreField
  rw [hr, key, key]

variable {U₁ U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {V V₂ : Config N (SequenceAverages.N0 S)} {A' A₂' : Form1 N (SequenceAverages.N0 S)}
  {α Bb κ η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ} {T : Finset (FinerIdx hj.le)} {lay : FinerIdx hj.le → ℕ}
  {Φ Φ' : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} {Y : Finset (scaleGrid S n).Idx}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The potentials at two quadruples whose pairs are transforms of each other on the cubes of `Y`** (`prop:r-potentials-pairs`(i)): the configurations at the
bonds and the second entries at the interior bonds. The terms are related by `Φ'_i(Ad_u𝐇) = Φ_i(𝐇)` at the forms of the family. -/
theorem layerPot_transform_pair (h : LayerSetting O U₁ v₁ g A V A' α T Φ lay κ Bb η ts cζ ϱ Y) (hκ : 0 < κp) (hmM : 3 ≤ mw)
    (h' : LayerSetting O U' v' g A₂ V₂ A₂' α T Φ' lay κ Bb η ts cζ ϱ Y) (hle : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier)
    (hq : VOk G (Quad.move U₁ v₁)) (hq' : VOk G (Quad.move U' v'))
    (hU : ∀ μ x, x ∈ (TT).ef ⁻¹' gset S n Y → x + unit _ μ ∈ (TT).ef ⁻¹' gset S n Y →
      (Quad.move U' v').U μ x = ((Quad.move U₁ v₁).gauge u).U μ x)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n Y) μ x → (Quad.move U' v').J μ x = ((Quad.move U₁ v₁).gauge u).J μ x)
    (h16 : ∀ i ∈ T, i.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, i.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hΦ : ∀ i ∈ T, i.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S i.dom n V F.β h H → FieldBounds S i.dom n V₂ F.β h (AdF1 u H) → Φ' i (AdF1 u H) = Φ i H) :
    layerPot O (Quad.move U' v') g A₂ T Φ' h'.conn_reads Y = layerPot O (Quad.move U₁ v₁) g A T Φ h.conn_reads Y := by
  have hc := h.conn_reads
  have hT' := h'.conn_reads
  have hd' := h'.data
  -- the quadruple with the configuration of `q` whose transform has the forms of `q'`
  obtain ⟨u', hu'⟩ : ∃ u' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, u' = fun x => (u x)⁻¹ := ⟨_, rfl⟩
  have huu : ∀ x, u' x * u x = 1 := fun x => by rw [hu']; exact inv_mul_cancel _
  have huu' : ∀ x, u x * u' x = 1 := fun x => by rw [hu']; exact mul_inv_cancel _
  have hu'G : ∀ x, u' x ∈ G.carrier := fun x => by rw [hu']; exact G.carrier.inv_mem (hu x)
  obtain ⟨mid, hmid⟩ : ∃ mid : Quad (TT) N, mid = ⟨((Quad.move U₁ v₁).gauge u).U, (Quad.move U' v').K, (Quad.move U' v').ψ, (Quad.move U' v').p⟩ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Quad (TT) N, r = mid.gauge u' := ⟨_, rfl⟩
  have hrU : r.U = (Quad.move U₁ v₁).U := by
    rw [hr, hmid]
    have e := congrArg Quad.U (quad_gauge_gauge_inv (Quad.move U₁ v₁) huu)
    exact e
  have hrg : r.gauge u = mid := by rw [hr]; exact quad_gauge_gauge_inv mid huu'
  have hEq : mid.EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y) := by
    rw [hmid]
    exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(hU μ x h1 h2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hrok : VOk G r := by
    refine ⟨fun μ x => by rw [hrU]; exact hq.1 μ x, fun μ ν x => ?_⟩
    rw [hr, hmid]
    exact (congrArg (Ad (u' x)) (hq'.2 μ ν x)).trans (map_neg (AdL (u' x)) _)
  have hrJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n Y) μ x → r.J μ x = (Quad.move U₁ v₁).J μ x := fun μ x hI => by
    have e1 : mid.J μ x = (Quad.move U' v').J μ x := by
      rw [hmid]
      exact quadJ_congr_interior (Φ := Quad.move U' v') hI (fun ν y h1 h2 => (hU ν y h1 h2).symm) rfl rfl rfl
    have e2 : r.J μ x = Ad (u' x) (mid.J μ x) := by
      rw [hr]; exact congrFun (congrFun (WalkFamilies.J_gauge mid u') μ) x
    have e3 : ((Quad.move U₁ v₁).gauge u).J μ x = Ad (u x) ((Quad.move U₁ v₁).J μ x) :=
      congrFun (congrFun (WalkFamilies.J_gauge (Quad.move U₁ v₁) u) μ) x
    have e4 : ∀ M : Mat, Ad (u' x) (Ad (u x) M) = M := fun M =>
      (Ad_mul (u' x) (u x) M).symm.trans ((congrArg (fun w => Ad w M) (huu x)).trans (Ad_one M))
    rw [e2, e1, hJ μ x hI, e3]
    exact e4 _
  have hvr : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p) → LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) :=
    fun hv => by
      rw [hr]
      exact ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hv.2.1 μ ν x),
        fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hv.2.2.1 x), fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hv.2.2.2 μ x)⟩
  have hrm : Quad.move r.U ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) = r := quad_eq_move r
  have hmm : Quad.move mid.U ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p) = mid := quad_eq_move mid
  have hrows : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g r A = rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A := by
    unfold rowsQ; rw [hrU]
  have hmv : (∃ i ∈ T, i.hat ⊆ Y) → LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p) := fun ⟨i, hi, hiY⟩ => by
    have h1 := (hd' i hi hiY).lie
    rw [hmid]
    exact ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hXY : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → i.hat ∪ (Y \ i.hat) = Y := fun i hi => Finset.union_sdiff_of_subset hi
  have hrd : ∀ i ∈ T, i.hat ⊆ Y → FieldData O r.U ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) g A i.hat (Y \ i.hat) := fun i hi hiY => by
    refine ⟨hvr (hmv ⟨i, hi, hiY⟩), fun μ ν x => hrok.2 ν μ x, ?_, fun W hW => ?_, (hd' i hi hiY).disj⟩
    · rw [hrm, hr]
      refine admissible_QXT_gauge hG hle hu'G (admissible_QXT_eqOn G F.ccube F.cE F.RX γ F.β (hd' i hi hiY).adm ?_)
      rw [hXY i hiY]; exact hEq
    · rw [hrm, hrows]; exact (h.data i hi hiY).small W hW
  -- the forms at `r` and at `q`
  have hf : ∀ i ∈ T, i.hat ⊆ Y → ∀ p, rangedField O r g A i.hat (Y \ i.hat) p = rangedField O (Quad.move U₁ v₁) g A i.hat (Y \ i.hat) p :=
    fun i hi hiY p => rangedField_rep hmM hq hrok (h.data i hi hiY).adm (hrm ▸ (hrd i hi hiY).adm) hrU (fun μ x hx => hrJ μ x (by rw [hXY i hiY] at hx; exact isInteriorBond_mono Set.inter_subset_left hx)) p
  set c : (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ S n)) → StepConstituent N S n := fun x =>
    (layerCauchyTerm x.1.1 (hc x.1.1 x.1.2).1 (Φ x.1.1) (hc x.1.1 x.1.2).2).constituent (mem_stepSupp hj.le) x.2 with hcdef
  set c' : (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ S n)) → StepConstituent N S n := fun x =>
    (layerCauchyTerm x.1.1 (hT' x.1.1 x.1.2).1 (Φ' x.1.1) (hT' x.1.1 x.1.2).2).constituent (mem_stepSupp hj.le) x.2 with hcdef'
  by_cases hne : ∃ i ∈ T, i.hat ⊆ Y
  swap
  · exact (constituentPot_eq_zero _ fun x _ hX => hne ⟨x.1.1, x.1.2, hX⟩).trans (constituentPot_eq_zero _ fun x _ hX => hne ⟨x.1.1, x.1.2, hX⟩).symm
  have h1 := constituentPot_transform (O := O) (c := c) (T := T.attach.sigma fun i => stepActive S n i.1.natural) (Y := Y) (U₁ := r.U)
    (v₁ := ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p)) (Ug := mid.U) (vg := ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p)) hκ
    (K' := fun x => (c' x).K) (fun x => (c' x).reads) (fun x => (c' x).vanishes)
    (fun x _ hX => hrd x.1.1 x.1.2 hX) (fun x _ hX => hd' x.1.1 x.1.2 hX) (hmv hne) (fun μ ν x => by rw [hmid]; exact hq'.2 ν μ x) (fun x => hle (hu x))
    (fun x M => by rw [SmallPlaquettes.norm_Ad_unitary G (hu x)]; linarith only [norm_nonneg M]) (by rw [hrm, hmm]; exact hrg) (by rw [hmm]; exact hEq)
    (fun x _ hX => by rw [hrm, hrows]; exact h16 x.1.1 x.1.2 hX) (fun x _ hX => by rw [hrm, hrows]; exact hrow x.1.1 x.1.2 hX) fun x _ hX p hp => by
      rw [hrm]
      obtain ⟨⟨i, hi⟩, k⟩ := x
      have e := hf i hi hX p
      have hb := h.fieldBounds hi hX hp
      have hYi : i.hat ∪ (Y \ i.hat) = Y := Finset.union_sdiff_of_subset hX
      -- the form at the second quadruple is the transform
      have hb' := h'.fieldBounds hi hX hp
      have e' : ∀ x, S.ef x ∈ gset S n (i.hat ∪ (Y \ i.hat)) → ∀ μ, rangedField O (Quad.move U' v') g A₂ i.hat (Y \ i.hat) p μ x =
          Ad (u x) (rangedField O (Quad.move U₁ v₁) g A i.hat (Y \ i.hat) p μ x) := fun x hx μ => by
        have h3 := rangedField_transform (hrd i hi hX) (hd' i hi hX) (Ug := mid.U) (vg := ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p))
          (hmv hne) (fun μ ν x => by rw [hmid]; exact hq'.2 ν μ x) (fun x => hle (hu x))
          (fun x M => by rw [SmallPlaquettes.norm_Ad_unitary G (hu x)]; linarith only [norm_nonneg M]) (by rw [hrm, hmm]; exact hrg)
          (by rw [hmm, hYi]; exact hEq.mono Set.inter_subset_left) (by rw [hrm, hrows]; exact h16 i hi hX) (by rw [hrm, hrows]; exact hrow i hi hX) hp hx μ
        rw [hrm, e] at h3
        exact h3
      have hfull : rangedField O (Quad.move U' v') g A₂ i.hat (Y \ i.hat) p = AdF1 u (rangedField O (Quad.move U₁ v₁) g A i.hat (Y \ i.hat) p) := by
        funext μ x
        by_cases hx : S.ef x ∈ gset S n (i.hat ∪ (Y \ i.hat))
        · exact e' x hx μ
        · refine (rangedField_eq_zero (hd' i hi hX) hp hx μ).trans ?_
          exact ((congrArg (Ad (u x)) (rangedField_eq_zero (h.data i hi hX) hp hx μ)).trans (map_zero (AdL (u x)))).symm
      rw [hfull] at hb'
      have hR := rangedField_mem_lieC O (Quad.move U₁ v₁) g A i.hat (Y \ i.hat) p
      have hη : 0 < η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) :=
          mul_pos h.η_pos (h.factor_mem _).1
      have hlt := h.lt_ts (n - lay i - 1)
      show (c' ⟨⟨i, hi⟩, k⟩).K (AdF1 u (rangedField O r g A i.hat (Y \ i.hat) p)) = (c ⟨⟨i, hi⟩, k⟩).K (rangedField O r g A i.hat (Y \ i.hat) p)
      rw [e]
      refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun t ht => ?_
      have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      have hc0 := h.cζ_nonneg
      have hr : 0 < (ts - η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1)) /
          ((1 + 3 * cζ) * (η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1))) :=
              div_pos (sub_pos.2 hlt) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with τ hτ
      obtain ⟨s, h1, h2⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hj.le h.V_mem h.β_le hη hc0 hb (h.zeta k i.dom) ht1
        (mem_ball_zero_iff.1 hτ)
      obtain ⟨s', h1', h2'⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hj.le h'.V_mem h.β_le hη hc0 hb' (h.zeta k i.dom) ht1
        (mem_ball_zero_iff.1 hτ)
      rw [← AdF1_scaleForm] at h2'
      exact hΦ i hi hX _ (FieldFam.scaleForm_mem hR hG _) (max s s') (max_lt h1 h1') (h2.mono_h (le_max_left _ _)) (h2'.mono_h (le_max_right _ _))
  refine Eq.trans h1 ?_
  show constituentPot O (Quad.move r.U ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p)) g A (T.attach.sigma fun i => stepActive S n i.1.natural) c Y =
    constituentPot O (Quad.move U₁ v₁) g A (T.attach.sigma fun i => stepActive S n i.1.natural) c Y
  rw [hrm, constituentPot_filter, constituentPot_filter (c := c) (Quad.move U₁ v₁)]
  unfold constituentPot rangedPotential
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨-, hX⟩ := Finset.mem_filter.1 hx
  have e : (c x).fn O r g A Y = (c x).fn O (Quad.move U₁ v₁) g A Y := funext fun s => congrArg (c x).K (hf x.1.1 x.1.2 hX (extPar s))
  exact congrArg (HSMul.hSMul _) (congrArg (fun φ => term Finset.univ.toList σ φ 0) e)

/-! ### The potentials of the terms of the operation -/

omit [NeZero N] in
/-- Along the trivial transformation nothing changes. -/
theorem AdF1_one {S : SeqDom} (H : Form1 N (SequenceAverages.N0 S)) : AdF1 (fun _ => 1) H = H :=
  funext fun ν => funext fun x => Ad_one (H ν x)

section Created

variable {Pr Pr' : Type*} {𝓛 : Set Pr} {𝓛' : Set Pr'} {w : Pr → QuadCoord hG (S := WalkFamilies.walkSeq S n mw hmw' hC)}
  {w' : Pr' → QuadCoord hG (S := WalkFamilies.walkSeq S n mw hmw' hC)}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {W : Pr → Config N (SequenceAverages.N0 S)} {W' : Pr' → Config N (SequenceAverages.N0 S)}
  {B₁ : Pr → Form1 N (SequenceAverages.N0 S)} {B₂ : Pr' → Form1 N (SequenceAverages.N0 S)}
  {P : Pr → FinerIdx hj.le → BaseForms N S} {P' : Pr' → FinerIdx hj.le → BaseForms N S} {m : MoveNums}
  {X' : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {t : ℝ}

/-- **The potentials `𝐕_𝐑(Y; q', Ad_uA) = 𝐕_𝐑(Y; q, A)`** (`prop:r-potentials-pairs`(i)) at two quadruples whose pairs are on `X'` transforms of each other:
for the trivial transformation, which is the locality in the pair, and at real pairs, for terms which are invariant at real pairs. The hypothesis on the rows is
`exists_rows_transform`. -/
theorem CreatedSetting.createdPot_pair (h : CreatedSetting O U₁ w g T f 𝔇 W B₁ α P m κ Bb η cζ ϱ X' Sb 𝓛 t)
    (h' : CreatedSetting O U' w' g T f 𝔇 W' B₂ α P' m κ Bb η cζ ϱ X' Sb 𝓛' t) (hκ : 0 < κp) (hmM : 3 ≤ mw)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {l : Pr} (hl : l ∈ 𝓛) {l' : Pr'} (hl' : l' ∈ 𝓛')
    (hu : ∀ x, u x ∈ G.carrier) (hle : G.carrier ≤ G.complexified)
    (hinv : (∀ x, u x = 1) ∨ (∀ i ∈ T, (P l i).IsReal G) ∧ (∀ i ∈ T, (P' l' i).IsReal G) ∧ ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i))
    (hq : VOk G (WalkFamilies.pt hG U₁ (w l))) (hq' : VOk G (WalkFamilies.pt hG U' (w' l')))
    (hU : ∀ μ x, x ∈ (TT).ef ⁻¹' gset S (n + 1) X' → x + unit _ μ ∈ (TT).ef ⁻¹' gset S (n + 1) X' →
      (WalkFamilies.pt hG U' (w' l')).U μ x = ((WalkFamilies.pt hG U₁ (w l)).gauge u).U μ x)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S (n + 1) X') μ x →
      (WalkFamilies.pt hG U' (w' l')).J μ x = ((WalkFamilies.pt hG U₁ (w l)).gauge u).J μ x)
    (h16 : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∀ i ∈ T, i.hat ⊆ Y →
      16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
            (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U₁ (w l)) A)) ≤ c₁₂)
    (hrow : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∀ i ∈ T, i.hat ⊆ Y →
      ∀ b : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
        rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U' (w' l')) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) b.val =
          Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
            (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U₁ (w l)) A b.val))
    {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) {A : Fd N S n} (hA : A ∈ SmallFd G (S₀ S n Sb Y) t) :
    createdPot O U' w' g T f hT X' Y l' (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = createdPot O U₁ w g T f hT X' Y l A := by
  unfold createdPot
  split_ifs with hX
  swap
  · rfl
  have s1 := h.setting l hl Y hY hX A hA
  have s2 := h'.setting l' hl' Y hY hX _ (smallFd_adF (u := u ∘ SFCov.ups (hS S) S.mT S.k n) (fun x => hu _) hA)
  have hsub : (TT).ef ⁻¹' gset S n Y ⊆ (TT).ef ⁻¹' gset S (n + 1) X' := fun x hx =>
    (gset_subset_iff hj).2 hX (gset_enlarge_subset hj Y ((gset_subset_iff hj.le).2 (Cubes.subset_enlargeIter 3 Y) hx))
  have hdom : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → RetainedSmallField.fineSet S i.dom ⊆ (TT).ef ⁻¹' gset S (n + 1) X' := fun i hi x hx =>
    i.dom_subset_coarse ((coarseSet_mono hi).trans hX) hx
  refine layerPot_transform_pair (V := W l) (V₂ := W' l') s1.layerSetting hκ hmM s2.layerSetting hle hu hq hq' (fun μ x h1 h2 => hU μ x (hsub h1) (hsub h2))
    (fun μ x hx => hJ μ x (isInteriorBond_mono hsub hx)) (h16 Y hY hX A hA) (hrow Y hY hX A hA) fun i hi hiY H hH s hs hb hb₂ => ?_
  have hcfg : ∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S i.dom) μ, (quadPair (WalkFamilies.pt hG U' (w' l'))).1 μ x =
      (quadPair (WalkFamilies.pt hG U₁ (w l))).1.gauge u μ x := fun μ x hx => hU μ x (hdom i hiY hx.1) (hdom i hiY hx.2)
  have hsec : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ x → (quadPair (WalkFamilies.pt hG U' (w' l'))).2 μ x =
      Ad (u x) ((quadPair (WalkFamilies.pt hG U₁ (w l))).2 μ x) := fun μ x hx =>
    (hJ μ x (isInteriorBond_mono (hdom i hiY) hx)).trans (congrFun (congrFun (WalkFamilies.J_gauge (S := TT) (WalkFamilies.pt hG U₁ (w l)) u) μ) x)
  rcases hinv with h1 | ⟨hP, hP', hr⟩
  · obtain rfl : u = fun _ => 1 := funext h1
    rw [AdF1_one]
    refine (hT i hi).2.pairMove (fun μ x hx => (hcfg μ x hx).trans ?_) (fun μ x hx => (hsec μ x hx).trans (Ad_one _)) fun _ _ _ => rfl
    show 1 * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
    rw [_root_.inv_one, one_mul, mul_one]
    rfl
  · exact (s1.term i hi).pairFn_gauge (s2.term i hi) (hP i hi) (hP' i hi) s1.V_mem s2.V_mem hu (hr i hi) hcfg hsec hH hs hb hb₂

end Created

end CoreLean.WilsonLoop

end
