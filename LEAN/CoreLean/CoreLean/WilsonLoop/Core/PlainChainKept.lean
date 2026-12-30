module

public import CoreLean.WilsonLoop.Core.AssignedTermKept
public import CoreLean.WilsonLoop.Core.DensityTermsDomain
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic

/-!
# Reading a kept relic term along a move of the plain pair

Core, `lem:kept-pieces` and `def:evaluation-pairs`(iii). The parent of the move
at scale `m` is the plain pair at scale `m + 1`. The domain clause of the old
term uses the order `n` even at the anchors of a region of scale `m`.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : SeqDom} {ρ : StepRadii} {𝓡 : Set (Root S N)}

/-- The pair on the line of `lem:kept-pieces` with its own current. -/
def keptPair (S : SeqDom) (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (Y : Finset (Site (SequenceAverages.N0 S))) (W : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) (z : ℂ) : PairOn N Y :=
  PairOn.ofCurrent (aC S) hG Y (expMul (aC S) (cutForm (bondsSet S X) (z • H)) W)

section Move

variable {Q : PairSetting hG S} {P : PairData S N} {m n : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X Za : Set (Tor (ellT S.L S.mT))}
  {Y : Finset (Site (SequenceAverages.N0 S))}
  {Z ts b θ : ℝ} {H : Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- The pair and its current on the line are holomorphic, also at non-interior bonds. -/
theorem analyticAt_keptPair (W : Config N (SequenceAverages.N0 S)) (z : ℂ) :
    AnalyticAt ℂ (fun z ↦ (keptPair S hG X Y W H z).toAmbient) z := by
  refine PairOn.analyticAt_toAmbient_ofCurrent _ _ _ (U := fun z ↦ expMul (aC S)
    (cutForm (bondsSet S X) (z • H)) W) fun μ x ↦ ?_
  refine analyticAt_expMul (A := fun z ↦ cutForm (bondsSet S X) (z • H)) (U := fun _ ↦ W)
    ?_ analyticAt_const
  by_cases hx : (μ, x) ∈ bondsSet S X
  · simp only [cutForm, ite_eq_left hx, Pi.smul_apply]
    exact analyticAt_id.smul analyticAt_const
  · simp only [cutForm, ite_eq_right hx]
    exact analyticAt_const

/-- The step moves precisely the current of the plain pair. -/
theorem keptPair_eq_move (hJ : P.J = current (aC S) hG P.Ub) (z : ℂ) :
    let q := P.move hG m Ω X (cutForm (bondsSet S X) (z • H)) 0
    keptPair S hG X Y P.Ub H z = pairRestrict Y (q.Ub, q.J) := by
  intro q
  have e : q.Ub = expMul (aC S) (cutForm (bondsSet S X) (z • H)) P.Ub := by
    funext μ x
    rw [expMul, mul_smul]
    rfl
  have e' : q.J = current (aC S) hG (expMul (aC S) (cutForm (bondsSet S X) (z • H)) P.Ub) := by
    simpa only [add_zero] using PairData.move_J_eq (j := m) (Ω := Ω) (X := X)
      (hG := hG) (D := 0) P (hJ.trans (add_zero _).symm) (cutForm (bondsSet S X) (z • H))
  rw [e, e']
  rfl

/-- Room left by the move at scale `m` suffices at any later order. -/
theorem MovePair.keptRoom (M : MovePair Q ρ 𝓡 P m m Ω X X ts (1 / 2))
    (hm : m ≤ n) (P' : PairData S N) (A : Form1 N (SequenceAverages.N0 S))
    (h : (P'.move hG m Ω X A 0).HasRoom Q ρ m (ρ.θ * ρ.β / 8) Za) :
    (P'.move hG m Ω X A 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Za := by
  obtain ⟨A', K, ψ, p, h⟩ := h
  have hv := M.valid
  refine ⟨A', K, ψ, p, h.mono Q.βd_pos.le M.zero M.anti ?_ hv.ρ₀_nonneg hv.ρ₁_nonneg
    (zero_le_one.trans hv.one_le_CJ)⟩
  intro i _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hm i))
    (div_nonneg (mul_nonneg (by linarith only [hv.half_le]) hv.β_nonneg) (by norm_num))) _

/-- Every member is a joined move of kind (iii). The real point is obtained
separately from the family of the parent. -/
theorem MovePair.keptMove (M : MovePair Q ρ 𝓡 P m m Ω X X ts (1 / 2))
    (hm : m ≤ n) (ht : 0 < ts) (ha : 8 * (ts * (1 / 2)) ≤ θ)
    (hb : Z * b ≤ ts / 2 * (1 / 2)) (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hB : FieldBounds S X m P.U Q.βd b H) {z : ℂ} (hz : z ∈ ball (0 : ℂ) Z) :
    let A := cutForm (bondsSet S X) (z • H)
    let q := P.move hG m Ω X A 0
    PairData.IsJoined Q ρ 𝓡 .strict q ∧ q.HasRoom Q ρ n (ρ.θ * ρ.β / 8) Za ∧
      AnchorMove S m X Za P.U A θ := by
  intro A q
  have hmem : ∀ μ x, (z • H) μ x ∈ G.lieC :=
    fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ (hH μ x)
  have hF := (hB.smul (mem_ball_zero_iff.mp hz).le).mono_h hb
  have ht' : ts / 2 < ts := half_lt_self ht
  have hA := M.anchorMove (m := m) (Za := Za) (θmv := θ) le_rfl
    (fun _ _ _ hw _ ↦ hw) (by simpa using ha) ht' (half_pos ht).le hF
  have hle : 1 / 4 * (θ * 4⁻¹ ^ (m - m)) ≤ θ := by
    rw [Nat.sub_self, pow_zero, mul_one]
    linarith only [ha, ht]
  refine ⟨M.joined hmem (by linarith only [ht]) hF, M.keptRoom hm P A
    ((M.hasRoom le_rfl hmem ht' hF (half_pos ht).le).mono M.zero M.anti
      (fun _ h ↦ ⟨h.1, h.1⟩)), ?_⟩
  exact ⟨fun μ x hx hb ↦ (hA.bond μ x hx hb).trans hle,
    fun μ ν x hx hp ↦ (hA.plaq μ ν x hx hp).trans hle⟩

/-- A holomorphic line of moved pairs gives a disc in the class of the term.
The only domain input is the clause for joined moves, also applied at the
zero move of the real point of the parent. -/
theorem MovePair.keptDisc (M : MovePair Q ρ 𝓡 P m m Ω X X ts (1 / 2))
    (hm : m ≤ n) (ht : 0 < ts) (ha : 8 * (ts * (1 / 2)) ≤ θ)
    (hb : Z * b ≤ ts / 2 * (1 / 2)) (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hB : FieldBounds S X m P.U Q.βd b H) (hZ : 1 < Z)
    (hJ : P.J = current (aC S) hG P.Ub)
    {π : CubeGrid (SequenceAverages.N0 S)} {Par : Type*} {B : BoundaryFamily N π m Par}
    {T : Finset π.Idx} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))}
    {rb : BoundaryRadii} {geo : BoundaryGeometry π}
    {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    {An : Finset (Site (SequenceAverages.N0 S))}
    (hsh : B.HasShapeAt G T Ωb rb geo Sd ad An)
    {F : ScaleForms N (SequenceAverages.N0 S)} {p : Par}
    {𝒜 : Set (PolydiscFamily (BdArgs N (SequenceAverages.N0 S) m (B.support T)))}
    (heval : ∀ φ, EvalFamilyIn Q ρ 𝓡 m Ω X (B.support T) (B.domain T F p) φ → φ ∈ 𝒜)
    (g : ℂ → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : ℂ → Fin m → Form1 N (SequenceAverages.N0 S))
    (hgm : ∀ z ∈ ball (0 : ℂ) Z, ∀ x, g z x ∈ G.complexified)
    (hg : ∀ z ∈ ball (0 : ℂ) Z, ∀ x, AnalyticAt ℂ (fun w ↦
      (g w x : Matrix (Fin N) (Fin N) ℂ)) z) (hh : AnalyticOnNhd ℂ h (ball 0 Z))
    (hcont : ∀ P' : PairData S N, P'.U = P.U → ∀ A : Form1 N (SequenceAverages.N0 S),
      PairData.IsJoined Q ρ 𝓡 .strict (P'.move hG m Ω X A 0) →
      (P'.move hG m Ω X A 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Za →
      AnchorMove S m X Za P'.U A θ → ∀ z ∈ ball (0 : ℂ) Z,
      (pairRestrict (B.support T) ((P'.move hG m Ω X A 0).Ub, (P'.move hG m Ω X A 0).J),
        g z, h z) ∈ B.domain T F p) :
    let V := fun z ↦ B T (keptPair S hG X (B.support T) P.Ub H z) F p (g z) (h z)
    B.KeptDisc T 𝒜 F p Z (V 0) (V 1) := by
  intro V
  let φ : PolydiscFamily (BdArgs N (SequenceAverages.N0 S) m (B.support T)) :=
    ⟨1, 0, fun _ ↦ Z, fun s ↦ (keptPair S hG X (B.support T) P.Ub H (s 0), g (s 0), h (s 0))⟩
  have hd (s : Fin 1 → ℂ) (hs : s ∈ φ.domain) : s 0 ∈ ball (0 : ℂ) Z :=
    hs (0 : Fin 1) (Set.mem_univ _)
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) Z := mem_ball_self (zero_lt_one.trans hZ)
  have hzero := (M.keptMove (Za := Za) hm ht ha hb hH hB hz).2.2
  have hcut : cutForm (bondsSet S X) ((0 : ℂ) • H) = 0 := by
    funext i x
    simp [cutForm]
  rw [hcut] at hzero
  have hr : BoundaryRead.RealPoint Q ρ 𝓡 m Ω X (B.support T) P.U (B.domain T F p) := by
    refine M.realPoint (Zs := Za) le_rfl ht (r₀ := g 0) (h₀ := h 0) fun P₀ e h₁ h₂ ↦
      hcont P₀ e 0 h₁ (M.keptRoom hm P₀ 0 h₂) ?_ 0 hz
    rwa [e]
  have he (z : ℂ) := keptPair_eq_move (H := H) (Y := B.support T) (m := m) (Ω := Ω)
    (X := X) hJ z
  have hdom : Set.MapsTo φ.toFun φ.domain (B.domain T F p) := by
    intro s hs
    obtain ⟨hj, hrm, ham⟩ := M.keptMove (Za := Za) hm ht ha hb hH hB (hd s hs)
    change (keptPair S hG X (B.support T) P.Ub H (s 0), g (s 0), h (s 0)) ∈ _
    rw [he]
    exact hcont P rfl _ hj hrm ham _ (hd s hs)
  have hclass : φ ∈ 𝒜 := by
    refine heval φ ⟨1, P.U, fun _ ↦ G.carrier.one_mem, fun s hs ↦ ?_, hr⟩
    refine ⟨_, (M.keptMove (Za := Za) hm ht ha hb hH hB (hd s hs)).1,
      rfl, rfl, rfl, rfl, ?_⟩
    rw [PairOn.gauge_one, ← he]
    exact ⟨rfl, fun _ _ ↦ rfl⟩
  have hhol : φ.IsHolomorphic (B.tripleEmbedding T) := by
    intro s hs
    have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt s
    have hq := analyticAt_keptPair (hG := hG) (X := X) (Y := B.support T) (H := H) P.Ub (s 0)
    have ha' := hq.prod ((analyticAt_pi_iff.2 (hg _ (hd s hs))).prod (hh _ (hd s hs)))
    exact (ha'.comp_of_eq hp rfl).differentiableAt.differentiableWithinAt
  obtain ⟨𝒟, _, _, _, hshape, _, hT, _⟩ := hsh.shape
  refine ⟨φ, hclass, hhol, hdom, hshape.holomorphicAlong T hT F p φ (Set.mem_univ _) hhol ?_,
    fun z _ ↦ z, differentiableOn_pi.2 (fun _ ↦ differentiableOn_id),
    fun z hz _ _ ↦ hz, ?_, rfl, rfl⟩
  · intro s hs
    have hmem := (M.keptMove (Za := Za) hm ht ha hb hH hB (hd s hs)).1
    obtain ⟨_, hj⟩ := hmem
    refine ⟨hdom hs, ?_, hgm _ (hd s hs), fun i μ x hx ↦
      ((hshape.domain_admissible T hT F p _ (hdom hs)).2 i μ x hx).1⟩
    refine PairOn.memComplexified_ofCurrent _ hG ?_
    intro μ x
    have hu := hj.mem.2.pair_mem μ x
    change MovedPlaquette.move P.Ub _ (a0 S) μ x ∈ G.complexified at hu
    rw [expMul, mul_smul]
    exact hu
  · intro i _
    show dist (1 : ℂ) 0 < Z
    rwa [dist_zero_right, norm_one]

end Move

namespace CoreTerm

variable [CompactSpace G.carrier] {C : CubeSystem} {n R R₀ : ℕ} [NeZero R] [NeZero R₀]
  {t : CoreTerm C G n} {c : DensityConstants C G} {Sp : DensitySpaces N C}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {hn : n ≤ D.toSeqDom.k}
  {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀}
  {Q : PairSetting hG D₀.toSeqDom} {𝓡₀ : Set (Root D₀.toSeqDom N)}
  {Da : ℕ} {θmv τ : ℕ → ℝ} {lam : ℝ}
  {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}

/-- The disc of `lem:kept-pieces` for the old relic term on the support of its label.
The class is the one in `IsDensityTerm.oldTerm_variesBy`. -/
theorem keptDisc_of_plainMove (r : {r // r ∈ t.label.relics}) (hm : r.1.1 < n)
    (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l)
    (hdef : t.IsDefinedAt c D hn Q ρ 𝓡₀ Da θmv τ 𝔉 (.inr r) lam)
    (heval : t.ContainsEvalFamilies c Sp D hn Q ρ 𝓡₀)
    {F : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} (hF : F ∈ 𝔉)
    (hFl : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending)
    {P : PairData D₀.toSeqDom N} (hJ : P.J = current (aC D₀.toSeqDom) hG P.Ub)
    {Z ts b : ℝ} (hZ : 1 < Z) (ht : 0 < ts)
    (ha : 8 * (ts * (1 / 2)) ≤ θmv r.1.1 * 4⁻¹ ^ (n - r.1.1))
    (hb : Z * b ≤ ts / 2 * (1 / 2))
    {H : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} (hH : ∀ μ x, H μ x ∈ G.lieC)
    (g : ℂ → Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : ℂ → Fin r.1.1 → Form1 N (SequenceAverages.N0 D.toSeqDom))
    (hgm : ∀ z ∈ ball (0 : ℂ) Z, ∀ x, g z x ∈ G.complexified)
    (hg : ∀ z ∈ ball (0 : ℂ) Z, ∀ x, AnalyticAt ℂ (fun w ↦
      (g w x : Matrix (Fin N) (Fin N) ℂ)) z) (hh : AnalyticOnNhd ℂ h (ball 0 Z)) :
    let Ωb := t.ownLayers D hn (.inr r)
    let o := t.oldTerm c D hn lam Ωb (.inr r)
    let X := C.toScales.toTorus (t.oldSupport D hn (.inr r) ∩ t.label.support)
    let Y := o.B.support o.X
    let rb : BoundaryRadii := ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
    let V := fun z ↦ o.B o.X (keptPair D₀.toSeqDom hG X Y P.Ub H z) F p (g z) (h z)
    MovePair Q ρ 𝓡₀ P r.1.1 r.1.1 D.toSeqDom.Ω X X ts (1 / 2) →
    IsRegularIn hG D₀.toSeqDom τ r.1.1 D.toSeqDom.Ω (t.marginZone D hn (.inr r)) P.U →
    FieldBounds D₀.toSeqDom X r.1.1 P.U Q.βd b H →
    (∀ z ∈ ball (0 : ℂ) Z, IsRotation G Ωb rb r.1.1 Y (g z) ∧ g z ∈ o.ad ∧
      IsBoundaryField G rb r.1.1 (o.geo.boundaryBondsIn o.Sd Y) (h z)) →
    o.B.KeptDisc o.X {φ | (φ.map (pullArgs D.size_eq_N0 fun x hx ↦
      (((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0
        (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl
        (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r)) x).2 hx)).map
        (BdArgs.cut (X := (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})) ∈
          Sp.relicFamiliesIn r.1.1 t.label.support
            ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})}
      F p Z (V 0) (V 1) := by
  intro Ωb o X Y rb V M hreg hB had
  let Za := anchorSites D Da r.1
  have hΩ : ∀ i ≤ r.1.1, D.toSeqDom.Ω i = C.toScales.toTorus (t.label.Ω i) := by
    intro i hi
    rw [DomainSeq.toSeqDom_Ω, hD _ (hi.trans hm.le)]
  refine MovePair.keptDisc (S := D₀.toSeqDom) (m := r.1.1) (Q := Q) (ρ := ρ)
    (Ω := D.toSeqDom.Ω) (P := P) (𝓡 := 𝓡₀) (X := X) (Za := Za)
    (F := F) (p := p) (π := o.π) (Par := t.Pending) (B := o.B) (T := o.X)
    (Ωb := Ωb) (rb := rb) (geo := o.geo) (Sd := o.Sd) (ad := o.ad) (An := o.An)
    M hm.le ht ha hb hH hB hZ hJ hdef.1 ?_ g h hgm hg hh ?_
  · exact fun φ Hφ ↦ heval lam Ωb r F p φ Hφ
  intro P' hU A hj hr ha' z hz
  obtain ⟨hg', had', hh'⟩ := had z hz
  refine hdef.2 F hF hFl p n le_rfl P' D.toSeqDom.Ω hΩ A hj ?_ ?_
    (by rw [hU]; exact hreg) _ _ hg' had' hh'
  · refine hr.mono M.zero M.anti fun x hx ↦ ⟨hx.1, ?_⟩
    obtain ⟨q, hq, hqx⟩ := hx.2
    have eq : q = r.1 := Finset.mem_singleton.mp hq
    subst q
    exact hqx
  · intro q hq
    have eq : q = r.1 := Finset.mem_singleton.mp hq
    subst q
    exact ha'

end CoreTerm

end CoreLean.WilsonLoop

end
