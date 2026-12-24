module

public import CoreLean.SFBlockKernel
public import CoreLean.GridLocalQ
public import CoreLean.GridLocalRD
public import CoreLean.GridRDsite
public import CoreLean.GridBallFacts

@[expose] public section

/-! # The projection `Π̃_B` under grid maps

`PBs_apply'`: `Π̃_B f` at a site `y` is `π(f(y))` when `y` is a block centre (`bc y = y`) whose block lies in `Ω`, and `0`
otherwise; stated through `bc` and `cen` (no membership in finite sets over the lattice of a local sequence). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The points of `𝐁` whose blocks lie in `Ω`, through `bc` and `cen`. -/
def InBD {m : ℕ} [NeZero m] (D : DomSeq m) (L : ℕ) (Ω : Set (Site m)) (y : Site m) : Prop :=
  bc D y = y ∧ ∀ x, cen L (D.sc y) x = y → x ∈ Ω

open scoped Classical in
lemma mem_BD_iff (S : SeqDom) (Ω : Set (Site (SequenceAverages.N0 S))) (y : Site (SequenceAverages.N0 S)) :
    y ∈ SFBounds.BD S Ω ↔ InBD S.toDomSeq S.L Ω y := by
  unfold SFBounds.BD InBD
  rw [Finset.mem_filter, mem_detB_iff_bc]
  refine and_congr_right fun _ => ⟨fun h x hx => h x ?_, fun h x hx => h x ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  · exact (Finset.mem_filter.1 hx).2

open scoped Classical in
/-- **`Π̃_B` at a site.** -/
lemma PBs_apply' [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Site (SequenceAverages.N0 S)))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Site (SequenceAverages.N0 S)) :
    PBs S hG Ω f y = if InBD S.toDomSeq S.L Ω y then piProj hG (f y) else 0 := by
  show SFBounds.extB S (SFBounds.piB S hG Ω (SFBounds.RpL S f)) y = _
  unfold SFBounds.extB
  by_cases hy : y ∈ detB S.toDomSeq
  · rw [dite_eq_left_of_eq_true (eq_true hy)]
    show (if SFBounds.ptOfBP S (SFBounds.toBP S y hy) ∈ SFBounds.BD S Ω then
      piProj hG (f (SFBounds.ptOfBP S (SFBounds.toBP S y hy))) else 0) = _
    rw [SFBounds.ptOfBP_toBP]
    by_cases hB : InBD S.toDomSeq S.L Ω y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_BD_iff S Ω y).2 hB)), ite_eq_left_of_eq_true _ _ (eq_true hB)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hB ((mem_BD_iff S Ω y).1 h)),
        ite_eq_right_of_eq_false _ _ (eq_false hB)]
  · rw [dite_eq_right_of_eq_false (eq_false hy)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hy ((mem_detB_iff_bc _ y).2 h.1))]

namespace WGrid

variable (G : WGrid)

/-- **The points of `𝐁` of the local sequences with their blocks in the balls correspond under `τ`.** -/
theorem inBD_iff [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {y : Site (SequenceAverages.N0 G.T)}
    (hy : y ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) :
    InBD (m := SequenceAverages.N0 G.T')
        ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq) (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq
        G.T'.L (ballC (hM := G.hM') (hR := G.hR') (G.cm q)
          ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) (G.τ.map y) ↔
      InBD (m := SequenceAverages.N0 G.T)
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq
        G.T.L (ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) y := by
  obtain ⟨hyX, hsc, hscj, -, hbox⟩ := G.ball_facts hq hy
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hqn := hq.2.2.1
  have hρB := G.hρB _ hqn
  have hNB := G.hNB _ hqn
  have hNB' := G.hNB' _ hqn
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hR0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  set j := ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq.sc y
    with hj
  have hjn : j ≤ (q.1 : ℕ) + 1 := by omega
  have hRj := G.hRR _ hqn j hjn
  obtain ⟨hbX, hbc, -, -⟩ := G.τ.local_block_agree G.hk G.hL _ _ U U' hyX hsc (by show j ≤ G.mw + G.n + 1; omega) (G.R q.1)
    (cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq)) hbox hRj (by omega) (by omega)
  have hodd : 2 * half G.S.L j + 1 = G.S.L ^ j := two_half_add_one G.S.L_odd _
  have hrad0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS (walkSeq G.S G.n G.mw G.hmw G.hC)) j : ℤ) := by positivity
  have hhalfR : (half G.S.L j : ℤ) ≤ (G.R q.1 : ℤ) := by omega
  have hhN : 2 * (half G.S.L j : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hhN' : 2 * (half G.S.L j : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  have hkT : j ≤ G.T.k := by have := G.hjk; show j ≤ G.S.k; omega
  have hkT' : j ≤ G.T'.k := by have := G.hjk; show j ≤ G.S'.k; rw [G.hk]; omega
  have hdM : G.T.L ^ j ∣ G.T.L ^ (G.T.mM + G.n + 1) := pow_dvd_pow _ (by show j ≤ G.mw + G.n + 1; omega)
  have hdN : G.T.L ^ j ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkT.trans (Nat.le_add_left _ _))) _
  have hdN' : G.T.L ^ j ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkT'.trans (Nat.le_add_left _ _))) _
  have hmc : ∀ {x : Site (SequenceAverages.N0 G.T)}, x ∈ G.X → cen G.S.L j x ∈ G.X →
      G.τ.map (cen G.S.L j x) = cen G.S.L j (G.τ.map x) := fun hx hcx =>
    G.τ.map_cen hdM hdN hdN' hhN hodd hx hcx
  have hL' : G.T'.L = G.S.L := G.hL
  have hsc' : ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
      (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq.sc (G.τ.map y) = j := hsc
  -- the sites of the block of `y`: within `half` of `y`
  have hcenX : ∀ x : Site (SequenceAverages.N0 G.T), cen G.S.L j x = y → x ∈ G.X := fun x hx => by
    have hw : ∀ i, |(-(y i - x i).valMinAbs)| ≤ (half G.S.L j : ℤ) := fun i => by
      rw [abs_neg, ← hx]; exact abs_vma_cen_sub G.S.L j hodd hhN x i
    have e : x = ofs y (fun i => -(y i - x i).valMinAbs) := ofs_neg_vma y x
    rw [e]
    exact (hbox _ fun i => (hw i).trans hhalfR).1
  constructor
  · rintro ⟨hb', hblk'⟩
    have hb : bc _ y = y := G.τ.injOn hbX hyX (hbc.symm.trans hb')
    refine ⟨hb, fun x hx => ?_⟩
    have hx1 : cen G.S.L j x = y := hx
    have hxX := hcenX x hx1
    have hc : cen G.S.L j (G.τ.map x) = G.τ.map y := by
      rw [← hmc hxX (by rw [hx1]; exact hyX), hx1]
    have hx' := hblk' (G.τ.map x) ((congrArg₂ (fun a b => cen a b (G.τ.map x)) hL' hsc').trans hc)
    obtain ⟨x₀, hx₀, he⟩ := hΩ' _ hx'
    rw [← G.τ.injOn (hΩX hx₀) hxX he]
    exact hx₀
  · rintro ⟨hb, hblk⟩
    refine ⟨hbc.trans (congrArg G.τ.map hb), fun x' hx' => ?_⟩
    have hx'' : cen G.S.L j x' = G.τ.map y :=
      ((congrArg₂ (fun a b => cen a b x') hL' hsc').symm.trans hx')
    have hw0 : ∀ i, |(-(G.τ.map y i - x' i).valMinAbs)| ≤ (half G.S.L j : ℤ) := fun i => by
      rw [abs_neg, ← hx'']; exact abs_vma_cen_sub G.S.L j hodd hhN' x' i
    obtain ⟨w, hw_eq⟩ : ∃ w : Fin 4 → ℤ, w = (fun i => -(G.τ.map y i - x' i).valMinAbs) ∘ G.τ.σ := ⟨_, rfl⟩
    have hw : ∀ i, |w i| ≤ (half G.S.L j : ℤ) := by rw [hw_eq]; exact fun i => hw0 _
    have hxw := hbox w fun i => (hw i).trans hhalfR
    have hs1 : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
    have hs2 : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hw i; omega
    have hτw : G.τ.map (ofs y w) = x' := by
      have e3 : w ∘ G.τ.σ.symm = fun i => -(G.τ.map y i - x' i).valMinAbs := by
        rw [hw_eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      rw [G.τ.map_ofs hyX hxw.1 hs1 hs2, e3]
      exact (ofs_neg_vma _ x').symm
    have hcw : cen G.S.L j (ofs y w) = y := by
      have hcX : cen G.S.L j (ofs y w) ∈ G.X := by
        have h1 := abs_vma_cen_sub G.S.L j hodd hhN (ofs y w)
        have e := ofs_vma (ofs y w) (cen G.S.L j (ofs y w))
        rw [e, ofs_ofs]
        refine (hbox _ fun i => ?_).1
        rw [Pi.add_apply]
        have h2 := hw i
        have h3 := h1 i
        have h4 := abs_add_le (w i) ((cen G.S.L j (ofs y w) i - ofs y w i).valMinAbs)
        omega
      refine G.τ.injOn hcX hyX ?_
      rw [hmc hxw.1 hcX, hτw, hx'']
    rw [← hτw]
    exact hΩmap _ (hblk _ hcw)

end WGrid

/-- **`P = G'Q'^*(Q'G'²Q'^*)^{-1}_{Π}Q'G'` under an intertwining map**: if `J` intertwines `Π` and `G'`, carries `ΠQ'`
on the range of `G'` and `Q'^*` on the range of `Π`, and is injective on the range of `Π` and onto the range of `Π'`,
then it carries `P`. -/
theorem Xop_transport_gen {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] (J : V →ₗ[ℂ] V') {PB Gp Qs Q : Module.End ℂ V}
    {PB' Gp' Qs' Q' : Module.End ℂ V'} (hPB : ∀ v, PB (PB v) = PB v) (hPB' : ∀ v, PB' (PB' v) = PB' v)
    (hJP : ∀ v, J (PB v) = PB' (J v)) (hG : ∀ g, J (Gp g) = Gp' (J g))
    (hQ : ∀ g, J (PB (Q (Gp g))) = PB' (Q' (J (Gp g)))) (hQs : ∀ v, PB v = v → J (Qs v) = Qs' (J v))
    (hsurj : ∀ w, PB' w = w → ∃ u, PB u = u ∧ J u = w) (hinj : ∀ u, PB u = u → J u = 0 → u = 0) (g : V) :
    J ((Gp ∘ₗ Qs ∘ₗ cinv PB (Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) ∘ₗ Q ∘ₗ Gp) g) =
      (Gp' ∘ₗ Qs' ∘ₗ cinv PB' (Q' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qs') ∘ₗ Q' ∘ₗ Gp') (J g) := by
  have hJT : ∀ v, PB' ((Q' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qs') (J (PB v))) = J (PB ((Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) (PB v))) := fun v => by
    show PB' (Q' (Gp' (Gp' (Qs' (J (PB v)))))) = J (PB (Q (Gp (Gp (Qs (PB v))))))
    rw [← hQs _ (hPB v), ← hG, ← hG, ← hQ]
  have hc := cinv_transport_gen J hPB hPB' hJP hJT hsurj hinj
  show J (Gp (Qs (cinv PB (Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) (Q (Gp g))))) =
    Gp' (Qs' (cinv PB' (Q' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qs') (Q' (Gp' (J g)))))
  rw [hG, hQs _ (P_cinv hPB _), ← cinv_P hPB, hc, hQ, hG, cinv_P hPB']

section LocalRD

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- A point of `𝐁` with its block in `Ω` lies in `Ω`. -/
lemma InBD.mem {m : ℕ} [NeZero m] {D : DomSeq m} {Ω : Set (Site m)} {y : Site m} (h : InBD D D.L Ω y) : y ∈ Ω :=
  h.2 y h.1

omit [NeZero N] in
/-- A site lies in the block of its point of `𝐁`. -/
lemma InBD.mem_bc {m : ℕ} [NeZero m] {D : DomSeq m} {Ω : Set (Site m)} {y : Site m} (h : InBD D D.L Ω (bc D y)) :
    y ∈ Ω :=
  h.2 y ((congrArg (fun j => cen D.L j y) (sc_bc D y)).trans rfl)

/-- The hypotheses at the sites of `Ω` of the local transports. -/
def LocalFacts (τ : GridMap T T' n X) (D : LocalSpec T) (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T')) (R : ℕ) (y : Site (SequenceAverages.N0 T)) : Prop :=
  y ∈ X ∧ (D'.toSeqDom).toDomSeq.sc (τ.map y) = (D.toSeqDom).toDomSeq.sc y ∧
    (D.toSeqDom).toDomSeq.sc y ≤ T.mM + n + 1 ∧ (∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z) ∧
    (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ X ∧ τ.CorrAt U U' (ofs y w)) ∧
    2 * (half T.L ((D.toSeqDom).toDomSeq.sc y) : ℤ) + (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc y) : ℤ) + 1 ≤
      (R : ℤ)

variable (hG : G.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (D : LocalSpec T)
  (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
  {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
  (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
  (hBD : ∀ y ∈ Ω, InBD (D'.toSeqDom).toDomSeq D'.toSeqDom.L Ω' (τ.map y) ↔ InBD (D.toSeqDom).toDomSeq D.toSeqDom.L Ω y)

include hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B` under the transport on `Ω`.** -/
theorem PBs_transport (w : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (PBs D.toSeqDom hG Ω w) = PBs D'.toSeqDom hG Ω' (τ.transportL Ω w) := by
  classical
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans ((PBs_apply' D.toSeqDom hG Ω w y).trans
      (Eq.trans ?_ (PBs_apply' D'.toSeqDom hG Ω' _ (τ.map y)).symm))
    by_cases hB : InBD (D.toSeqDom).toDomSeq D.toSeqDom.L Ω y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true ((hBD y hy).2 hB)),
        τ.transportL_map_mem _ (hΩX hy) hy]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hB ((hBD y hy).1 h))]
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans
      (Eq.trans ?_ (PBs_apply' D'.toSeqDom hG Ω' _ y').symm)
    exact (ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem h))).symm

include hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B` is injective on its range under the transport, and onto the range of `Π̃'_B`.** -/
theorem PBs_surj_inj :
    (∀ w', PBs D'.toSeqDom hG Ω' w' = w' → ∃ u, PBs D.toSeqDom hG Ω u = u ∧ τ.transportL Ω u = w') ∧
      ∀ u, PBs D.toSeqDom hG Ω u = u → τ.transportL Ω u = 0 → u = 0 := by
  classical
  refine ⟨fun w' hw' => ⟨PBs D.toSeqDom hG Ω (fun x => w' (τ.map x)), PBs_idem D.toSeqDom hG Ω _, ?_⟩, fun u hu h0 => ?_⟩
  · refine (PBs_transport hG τ D D' hΩX hΩmap hΩ' hBD _).trans ?_
    funext y'
    refine (PBs_apply' D'.toSeqDom hG Ω' _ y').trans (Eq.trans ?_ (congrFun hw' y'))
    refine Eq.trans ?_ (PBs_apply' D'.toSeqDom hG Ω' _ y').symm
    by_cases hB : InBD (D'.toSeqDom).toDomSeq D'.toSeqDom.L Ω' y'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true hB)]
      obtain ⟨y, hy, rfl⟩ := hΩ' y' (InBD.mem hB)
      exact congrArg (piProj hG) (τ.transportL_map_mem (fun x : Site (SequenceAverages.N0 T) => w' (τ.map x))
        (hΩX hy) hy)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB), ite_eq_right_of_eq_false _ _ (eq_false hB)]
  · funext x
    by_cases hx : x ∈ Ω
    · exact (τ.transportL_map_mem u (hΩX hx) hx).symm.trans (congrFun h0 _)
    · refine (congrFun hu x).symm.trans ((PBs_apply' D.toSeqDom hG Ω u x).trans ?_)
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hx (InBD.mem h))

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B Q'` under the transport on `Ω`**, on the functions supported in `Ω`. -/
theorem PBQd_transport (R : ℕ) (hfac : ∀ y ∈ Ω, LocalFacts τ D D' U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (u : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (hu : ∀ z, z ∉ Ω → u z = 0) :
    τ.transportL Ω (PBs D.toSeqDom hG Ω (Qd D.toSeqDom U u)) =
      PBs D'.toSeqDom hG Ω' (Qd D'.toSeqDom U' (τ.transportL Ω u)) := by
  classical
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    obtain ⟨hyX, hsc, hscn, hscT, hbox, hR⟩ := hfac y hy
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans ((PBs_apply' D.toSeqDom hG Ω _ y).trans
      (Eq.trans ?_ (PBs_apply' D'.toSeqDom hG Ω' _ (τ.map y)).symm))
    by_cases hB : InBD (D.toSeqDom).toDomSeq D.toSeqDom.L Ω y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true ((hBD y hy).2 hB))]
      obtain ⟨-, -, -, hblk⟩ := τ.local_block_agree hk hL D D' U U' hyX hsc hscn R hscT hbox hR hRN hRN'
      refine congrArg (piProj hG) (τ.local_Qd_pt hk hL D D' U U' u (τ.transportL Ω u) hyX hsc hscn R hscT hbox hR hRN hRN'
        fun w hw => ?_).symm
      have hzX := (hblk w hw).1
      by_cases hz : ofs (bc (D.toSeqDom).toDomSeq y) w ∈ Ω
      · exact τ.transportL_map_mem u hzX hz
      · exact (τ.transportL_map_nmem u hzX hz).trans (hu _ hz).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hB ((hBD y hy).1 h))]
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans
      (Eq.trans ?_ (PBs_apply' D'.toSeqDom hG Ω' _ y').symm)
    exact (ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem h))).symm

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`Q'^*` under the transport on `Ω`**, on the range of `Π̃_B`. -/
theorem Qsd_transport_PB (R : ℕ) (hfac : ∀ y ∈ Ω, LocalFacts τ D D' U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (hv : PBs D.toSeqDom hG Ω v = v) :
    τ.transportL Ω (Qsd D.toSeqDom U v) = Qsd D'.toSeqDom U' (τ.transportL Ω v) := by
  classical
  have hJv : τ.transportL Ω v = PBs D'.toSeqDom hG Ω' (τ.transportL Ω v) := by
    conv_lhs => rw [← hv]
    exact PBs_transport hG τ D D' hΩX hΩmap hΩ' hBD v
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    obtain ⟨hyX, hsc, hscn, hscT, hbox, hR⟩ := hfac y hy
    obtain ⟨hbX, -, -, -⟩ := τ.local_block_agree hk hL D D' U U' hyX hsc hscn R hscT hbox hR hRN hRN'
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans
      (τ.local_Qsd_pt hk hL D D' U U' v (τ.transportL Ω v) hyX hsc hscn R hscT hbox hR hRN hRN' ?_).symm
    by_cases hb : bc (D.toSeqDom).toDomSeq y ∈ Ω
    · exact τ.transportL_map_mem v hbX hb
    · refine (τ.transportL_map_nmem v hbX hb).trans ?_
      refine Eq.trans ?_ (congrFun hv _)
      exact ((PBs_apply' D.toSeqDom hG Ω v _).trans
        (ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (InBD.mem h)))).symm
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans ?_
    refine Eq.trans ?_ (Qsd_apply D'.toSeqDom U' _ y').symm
    have h0 : τ.transportL Ω v (bc (D'.toSeqDom).toDomSeq y') = 0 := by
      refine (congrFun hJv _).trans ((PBs_apply' D'.toSeqDom hG Ω' _ _).trans ?_)
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem_bc h))
    refine Eq.trans ?_ (congrArg (Ad _) h0).symm
    unfold Ad
    simp

omit [NeZero N] in
include hΩX hΩmap hΩ' in
/-- **`π_Ω` under the transport on `Ω`.** -/
theorem piF0_transport (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (SequenceOperators.piF0 hG Ω v) = SequenceOperators.piF0 hG Ω' (τ.transportL Ω v) := by
  classical
  have hF0 : ∀ {m : ℕ} [NeZero m] (Ω₀ : Set (Site m)) (f : Site m → Matrix (Fin N) (Fin N) ℂ) (y : Site m),
      SequenceOperators.piF0 hG Ω₀ f y = if y ∈ Ω₀ then piProj hG (f y) else 0 := fun Ω₀ f y => by
    show Ω₀.indicator (fun x => piProj hG (f x)) y = _
    rw [Set.indicator_apply]
  funext y'
  rw [hF0]
  split_ifs with hy'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    rw [τ.transportL_map_mem _ (hΩX hy) hy, τ.transportL_map_mem _ (hΩX hy) hy, hF0,
      ite_eq_left_of_eq_true _ _ (eq_true hy)]
  · exact τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`R_D = π_Ω - G'Q'^*(Q'G'²Q'^*)^{-1}_{Π_B}Q'G'` of the local sequences under the transport on `Ω`**, for scalar
Green functions `G'` carried by the transport and supported in `Ω`. -/
theorem Rop_transport (R : ℕ) (hfac : ∀ y ∈ Ω, LocalFacts τ D D' U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    {Gp : Module.End ℂ (Site (SequenceAverages.N0 D.toSeqDom) → Matrix (Fin N) (Fin N) ℂ)}
    {Gp' : Module.End ℂ (Site (SequenceAverages.N0 D'.toSeqDom) → Matrix (Fin N) (Fin N) ℂ)}
    (hGp : ∀ g, τ.transportL Ω (Gp g) = Gp' (τ.transportL Ω g)) (hGs : ∀ g z, z ∉ Ω → Gp g z = 0)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (Rop (SequenceOperators.piF0 hG Ω) (SFBounds.piB D.toSeqDom hG Ω) Gp
        (SequenceOperators.Qpseq D.toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U)
        (SequenceOperators.QpseqStar D.toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U) g) =
      Rop (SequenceOperators.piF0 hG Ω') (SFBounds.piB D'.toSeqDom hG Ω') Gp'
        (SequenceOperators.Qpseq D'.toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U')
        (SequenceOperators.QpseqStar D'.toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U')
        (τ.transportL Ω g) := by
  have e : ∀ {S : SeqDom} (Ω₀ : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S))
      (Gp₀ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
      Rop (SequenceOperators.piF0 hG Ω₀) (SFBounds.piB S hG Ω₀) Gp₀
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀) f =
      SequenceOperators.piF0 hG Ω₀ f -
        (Gp₀ ∘ₗ Qsd S U₀ ∘ₗ cinv (PBs S hG Ω₀) (Qd S U₀ ∘ₗ Gp₀ ∘ₗ Gp₀ ∘ₗ Qsd S U₀) ∘ₗ Qd S U₀ ∘ₗ Gp₀) f :=
    fun Ω₀ U₀ Gp₀ f => by
      unfold Rop
      rw [LinearMap.sub_apply, Xop_site]
  obtain ⟨hsurj, hinj⟩ := PBs_surj_inj hG τ D D' hΩX hΩmap hΩ' hBD
  refine (congrArg (τ.transportL Ω) (e (S := D.toSeqDom) Ω U Gp g)).trans ((map_sub _ _ _).trans
    (Eq.trans ?_ (e (S := D'.toSeqDom) Ω' U' Gp' (τ.transportL Ω g)).symm))
  refine congrArg₂ (· - ·) (piF0_transport hG τ hΩX hΩmap hΩ' g) ?_
  exact Xop_transport_gen (τ.transportL Ω) (PB := PBs D.toSeqDom hG Ω) (Gp := Gp) (Qs := Qsd D.toSeqDom U)
    (Q := Qd D.toSeqDom U) (PB' := PBs D'.toSeqDom hG Ω') (Gp' := Gp') (Qs' := Qsd D'.toSeqDom U')
    (Q' := Qd D'.toSeqDom U') (PBs_idem D.toSeqDom hG Ω) (PBs_idem D'.toSeqDom hG Ω')
    (PBs_transport hG τ D D' hΩX hΩmap hΩ' hBD) hGp
    (fun g' => PBQd_transport hG τ hk hL D D' U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' _ (hGs g'))
    (fun v hv => Qsd_transport_PB hG τ hk hL D D' U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' v hv) hsurj hinj g

end LocalRD

/-- **`G'` is supported in its domain.** -/
lemma Gp_supp [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (Ω : Set (Site (SequenceAverages.N0 S)))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 S)} (hz : z ∉ Ω) :
    SequenceOperators.Gp S hG inN log U aa Ω g z = 0 := by
  have h := congrFun (P_cinv (T := SequenceOperators.DeltaP S inN log U aa) (SequenceOperators.piF0_idem hG Ω) g) z
  refine h.symm.trans ?_
  show Ω.indicator (fun x => piProj hG (SequenceOperators.Gp S hG inN log U aa Ω g x)) z = 0
  exact Set.indicator_of_notMem hz _

namespace WGrid

variable (G : WGrid)

/-- **`R_D` of the local sequences of a cube with `CubeOK` under the transport on its ball**:
`J_Ω R_D(□) = R_D(τ□) J_Ω`, `Ω` the ball `B(□, ρ₀)` of the Dirichlet domain, in both invertibility cases. -/
theorem RsD_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    G.τ.transportL (ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0))
      (SFBounds.RsD (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom hG
        (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) g) =
    SFBounds.RsD (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq) (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom hG
        (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q)
          ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0))
      (G.τ.transportL (ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0))
        g) := by
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hbig0 := hq.2.2.2.2.2
  have hρB := G.hρB _ hqn
  have hNB := G.hNB _ hqn
  have hNB' := G.hNB' _ hqn
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hR0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have hRN : 4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hRN' : 4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  have hN : 4 * ((G.Rd q.1 : ℤ) + G.R q.1) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hN' : 4 * ((G.Rd q.1 : ℤ) + G.R q.1) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  have hdom : ∀ x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0),
      ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 → (G.T'.ef (G.τ.map x) ∈ G.T'.Ω i ↔ G.T.ef x ∈ G.T.Ω i) :=
    fun x hx i _ _ => G.hcorr x (hΩX hx) i
  refine Rop_transport hG G.τ G.hk G.hL _ _ U U' hΩX hΩmap hΩ' (fun y hy => G.inBD_iff hq hy) (G.R q.1)
    (fun y hy => ?_) hRN hRN' (fun g' => ?_) (fun g' z hz => ?_) g
  · obtain ⟨hyX, hsc, hscj, -, hbox⟩ := G.ball_facts hq hy
    exact ⟨hyX, hsc, by show _ ≤ G.mw + G.n + 1; omega, cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq), hbox, G.hRR _ hqn _ (by omega)⟩
  · exact Gp_cube_map hG G.τ G.hk G.hL rfl G.hme G.heM G.heM' q (by omega)
      (by have := G.hjk; show (q.1 : ℕ) + 1 ≤ G.S.k; omega) (G.hjT hq) (G.hjT' hq) href hci U U' hdom
      (G.hsmall q (G.hjT hq) hqn) (G.hsmall' q (G.hjT hq) hqn) (G.Rd q.1) (G.R q.1) (G.hRd q (G.hjT hq) hqn)
      (fun j hj => G.hRR _ hqn j hj) (cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq)) (fun w hw => hbig0 w fun i => (hw i).trans hρB) hN hN' g'
  · exact Gp_supp (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom hG
      (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)) g' hz

end WGrid

end GridMaps
end CoreLean
