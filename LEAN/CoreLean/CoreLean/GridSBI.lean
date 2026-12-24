module

public import CoreLean.WalkBlockDirichletAssembly
public import CoreLean.GridRDtrans
public import CoreLean.GridLocalLayer

@[expose] public section

/-! # The local block inverse `C_□` under grid maps (`lem:scalar-block-inverse-walks`)

`blockSiteInverse_site`: the compressed inverse on the data of the points of `𝐁` in `Ω`, carried to the site functions,
is the compressed inverse `(Qd G'² Qsd)^{-1}_{Π̃_B}` on the sites. `cinvB_transport`: it commutes with the transport on
`Ω` for local sequences whose `G'` is carried and supported in `Ω` (both invertibility cases). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- **The block inverse on the sites**: `extB (Q'G'²Q'^*)^{-1}_{Π_B} R = (Qd G'² Qsd)^{-1}_{Π̃_B}`. -/
theorem blockSiteInverse_site [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (Ω : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) :
    blockSiteInverse hG S Ω U =
      cinv (PBs S hG Ω) (Qd S U ∘ₗ SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω ∘ₗ SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω ∘ₗ Qsd S U) := by
  set E := SFBounds.extBL (N := N) S
  set R := SFBounds.RpL (N := N) S
  set PB := SFBounds.piB S hG Ω
  set Gp := SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω
  set M := Mop Gp (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U)
    (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U)
  have hRE : ∀ w, R (E w) = w := fun w => SFBounds.RpL_extBL S w
  have hEQ : ∀ f, E (R (Qd S U f)) = Qd S U f := fun f => by
    show E (R (E _)) = E _
    rw [hRE]
  have hQsdER : ∀ f, Qsd S U (E (R f)) = Qsd S U f := fun f => by
    show SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U (R (E (R f))) =
      SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U (R f)
    rw [hRE]
  have hM : E ∘ₗ M ∘ₗ R = Qd S U ∘ₗ Gp ∘ₗ Gp ∘ₗ Qsd S U := by
    refine LinearMap.ext fun f => ?_
    show E (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U (Gp (Gp
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U (R f))))) =
      Qd S U (Gp (Gp (Qsd S U f)))
    rw [QpseqStar_eq_QsdE, Qpseq_eq_RQd]
    show E (R (Qd S U (Gp (Gp (Qsd S U (E (R f))))))) = Qd S U (Gp (Gp (Qsd S U f)))
    rw [hEQ, hQsdER]
  have hPB : ∀ w, PB (PB w) = PB w := SFBounds.piB_idem S hG Ω
  have hJP : ∀ w, E (PB w) = PBs S hG Ω (E w) := fun w => by
    show E (PB w) = E (PB (R (E w)))
    rw [hRE]
  have hJT : ∀ w, PBs S hG Ω ((E ∘ₗ M ∘ₗ R) (E (PB w))) = E (PB (M (PB w))) := fun w => by
    show E (PB (R (E (M (R (E (PB w))))))) = _
    rw [hRE, hRE]
  have hinj : ∀ u, PB u = u → E u = 0 → u = 0 := fun u _ h => by rw [← hRE u, h, map_zero]
  have key : ∀ w, E (cinv PB M w) = cinv (PBs S hG Ω) (E ∘ₗ M ∘ₗ R) (E w) := fun w => by
    by_cases hK : IsUnit (ckern PB M)
    · have hK' : IsUnit (ckern (PBs S hG Ω) (E ∘ₗ M ∘ₗ R)) :=
        ckern_isUnit_transfer E hPB (PBs_idem S hG Ω) hK hJT
          (fun w' hw' => ⟨PB (R w'), hPB _, hw'⟩) hinj
      exact cinv_intertwine E hPB (PBs_idem S hG Ω) hK hK' hJP hJT w
    · have hK' : ¬ IsUnit (ckern (PBs S hG Ω) (E ∘ₗ M ∘ₗ R)) := fun h =>
        hK (ckern_isUnit_transfer_rev E hPB h hJP hJT hinj)
      rw [cinv_of_not_isUnit hK, cinv_of_not_isUnit hK', LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hPBER : ∀ f, PBs S hG Ω (E (R f)) = PBs S hG Ω f := fun f => by
    show E (PB (R (E (R f)))) = E (PB (R f))
    rw [hRE]
  refine LinearMap.ext fun f => ?_
  show E (cinv PB M (R f)) = _
  rw [key, hM, ← cinv_P (PBs_idem S hG Ω), hPBER, cinv_P (PBs_idem S hG Ω)]

/-- **`(QG'²Q^*)^{-1}_Π` under an intertwining map**: if `J` intertwines `Π` and `G'`, carries `ΠQ` on the range of
`G'` and `Q^*` on the range of `Π`, and is injective on the range of `Π` and onto the range of `Π'`, then it carries the
compressed inverse. -/
theorem cinvM_transport_gen {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] (J : V →ₗ[ℂ] V') {PB Gp Qs Q : Module.End ℂ V}
    {PB' Gp' Qs' Q' : Module.End ℂ V'} (hPB : ∀ v, PB (PB v) = PB v) (hPB' : ∀ v, PB' (PB' v) = PB' v)
    (hJP : ∀ v, J (PB v) = PB' (J v)) (hG : ∀ g, J (Gp g) = Gp' (J g))
    (hQ : ∀ g, J (PB (Q (Gp g))) = PB' (Q' (J (Gp g)))) (hQs : ∀ v, PB v = v → J (Qs v) = Qs' (J v))
    (hsurj : ∀ w, PB' w = w → ∃ u, PB u = u ∧ J u = w) (hinj : ∀ u, PB u = u → J u = 0 → u = 0) (g : V) :
    J (cinv PB (Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) g) = cinv PB' (Q' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qs') (J g) := by
  have hJT : ∀ v, PB' ((Q' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qs') (J (PB v))) = J (PB ((Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) (PB v))) := fun v => by
    show PB' (Q' (Gp' (Gp' (Qs' (J (PB v)))))) = J (PB (Q (Gp (Gp (Qs (PB v))))))
    rw [← hQs _ (hPB v), ← hG, ← hG, ← hQ]
  exact cinv_transport_gen J hPB hPB' hJP hJT hsurj hinj g

/-- **The block inverse of the local sequences under the transport on `Ω`.** -/
theorem cinvB_transport {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} [NeZero N]
    {GG : GaugeGroup N} (hG : GG.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (D : LocalSpec T) (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T')) {Ω : Set (Site (SequenceAverages.N0 T))}
    {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X) (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω')
    (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
    (hBD : ∀ y ∈ Ω, InBD (D'.toSeqDom).toDomSeq D'.toSeqDom.L Ω' (τ.map y) ↔
      InBD (D.toSeqDom).toDomSeq D.toSeqDom.L Ω y)
    (R : ℕ) (hfac : ∀ y ∈ Ω, LocalFacts τ D D' U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    {Gp : Module.End ℂ (Site (SequenceAverages.N0 D.toSeqDom) → Matrix (Fin N) (Fin N) ℂ)}
    {Gp' : Module.End ℂ (Site (SequenceAverages.N0 D'.toSeqDom) → Matrix (Fin N) (Fin N) ℂ)}
    (hGp : ∀ g, τ.transportL Ω (Gp g) = Gp' (τ.transportL Ω g)) (hGs : ∀ g z, z ∉ Ω → Gp g z = 0)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (cinv (PBs D.toSeqDom hG Ω) (Qd D.toSeqDom U ∘ₗ Gp ∘ₗ Gp ∘ₗ Qsd D.toSeqDom U) g) =
      cinv (PBs D'.toSeqDom hG Ω') (Qd D'.toSeqDom U' ∘ₗ Gp' ∘ₗ Gp' ∘ₗ Qsd D'.toSeqDom U') (τ.transportL Ω g) := by
  obtain ⟨hsurj, hinj⟩ := PBs_surj_inj hG τ D D' hΩX hΩmap hΩ' hBD
  exact cinvM_transport_gen (τ.transportL Ω) (PB := PBs D.toSeqDom hG Ω) (Gp := Gp) (Qs := Qsd D.toSeqDom U)
    (Q := Qd D.toSeqDom U) (PB' := PBs D'.toSeqDom hG Ω') (Gp' := Gp') (Qs' := Qsd D'.toSeqDom U')
    (Q' := Qd D'.toSeqDom U') (PBs_idem D.toSeqDom hG Ω) (PBs_idem D'.toSeqDom hG Ω')
    (PBs_transport hG τ D D' hΩX hΩmap hΩ' hBD) hGp
    (fun g' => PBQd_transport hG τ hk hL D D' U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' _ (hGs g'))
    (fun v hv => Qsd_transport_PB hG τ hk hL D D' U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' v hv) hsurj hinj g

namespace WGrid

variable (G : WGrid)

/-- **The ingredients of the local transports at a cube with `CubeOK`**: the facts at the sites of the ball, the size of
`R`, and the scalar Green functions `G'` of the local sequences carried by the transport on the ball. -/
lemma loc_ingr [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    (∀ y ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0),
      LocalFacts G.τ (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' (G.R q.1) y) ∧
    4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T : ℤ) ∧ 4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) ∧
    ∀ g, G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
        (SequenceOperators.Gp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
          (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) =
      SequenceOperators.Gp (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
          (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
        (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) := by
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hbig0 := hq.2.2.2.2.2
  have hρB := G.hρB _ hqn
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hR0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have hN : 4 * ((G.Rd q.1 : ℤ) + G.R q.1) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hN' : 4 * ((G.Rd q.1 : ℤ) + G.R q.1) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  have hdom : ∀ x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0),
      ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 → (G.T'.ef (G.τ.map x) ∈ G.T'.Ω i ↔ G.T.ef x ∈ G.T.Ω i) :=
    fun x hx i _ _ => G.hcorr x (hΩX hx) i
  have hRN : 4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hRN' : 4 * (G.R q.1 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  refine ⟨fun y hy => ?_, hRN, hRN', fun g' => ?_⟩
  · obtain ⟨hyX, hsc, hscj, -, hbox⟩ := G.ball_facts hq hy
    exact ⟨hyX, hsc, by show _ ≤ G.mw + G.n + 1; exact hscj.trans (by omega),
      cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq), hbox, G.hRR _ hqn _ hscj⟩
  · exact Gp_cube_map hG G.τ G.hk G.hL rfl G.hme G.heM G.heM' q (by omega)
      (by have := G.hjk; show (q.1 : ℕ) + 1 ≤ G.S.k; omega) (G.hjT hq) (G.hjT' hq) href hci U U' hdom
      (G.hsmall q (G.hjT hq) hqn) (G.hsmall' q (G.hjT hq) hqn) (G.Rd q.1) (G.R q.1) (G.hRd q (G.hjT hq) hqn)
      (fun j hj => G.hRR _ hqn j hj) (cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq))
      (fun w hw => hbig0 w fun i => (hw i).trans hρB) hN hN' g'

/-- **The local block inverse `C_□` of a cube with `CubeOK` under the transport on its ball**, in both invertibility
cases. -/
theorem localInv_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
        (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q g) =
      blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) := by
  obtain ⟨h1, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  obtain ⟨hfac, hRN, hRN', hGp⟩ := G.loc_ingr hG hq
  have e1 : blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q =
      blockSiteInverse hG (G.DL q (G.hjT hq)).toSeqDom
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) U := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.1)).trans
      (congrArg (fun Ω => blockSiteInverse hG (G.DL q (G.hjT hq)).toSeqDom Ω U) h1)
  have e2 : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
      blockSiteInverse hG (G.DL' q (G.hjT' hq)).toSeqDom
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U' := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans
      (congrArg (fun Ω => blockSiteInverse hG (G.DL' q (G.hjT' hq)).toSeqDom Ω U') h3)
  rw [e1, e2]
  have s1 := blockSiteInverse_site (G.DL q (G.hjT hq)).toSeqDom hG
    (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) U
  have s2 := blockSiteInverse_site (G.DL' q (G.hjT' hq)).toSeqDom hG
    (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U'
  refine (congrArg (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (LinearMap.congr_fun s1 g)).trans (Eq.trans ?_ (LinearMap.congr_fun s2 _).symm)
  exact cinvB_transport hG G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' hΩX hΩmap hΩ'
    (fun y hy => G.inBD_iff hq hy) (G.R q.1) hfac hRN hRN'
    (Gp := SequenceOperators.Gp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (Gp' := SequenceOperators.Gp (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
      (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)))
    hGp (fun g' z hz => Gp_supp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g' hz) g

end WGrid

end GridMaps
end CoreLean
