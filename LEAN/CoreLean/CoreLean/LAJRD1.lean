import CoreLean.GridRDtrans
import CoreLean.GridQ

/-! # The projection `R_D` of a sequence under a grid map

`GridRDtrans` carries `R_D = π_Ω − G'Q'^*(Q'G'²Q'^*)^{-1}_{Π_B}Q'G'` of the local sequences of a cube (`LocalSpec`) under
the transport on a set `Ω` (`Rop_transport`). The same argument applies to the sequences `T`, `T'` of the grid map
themselves, with the transports of the blocks of `T` (`GridMap.block_agree`, `GridMap.Qd_pt`, `GridMap.Qsd_pt`) in the
place of those of the local sequences: `PBs_transport_seq`, `PBs_surj_inj_seq`, `PBQd_transport_seq`,
`Qsd_transport_PB_seq`, `Rop_transport_seq`, at the sites of `Ω` with the facts `SeqFacts` (the scales correspond and
are at most `m_M + n + 1`, and the boxes of the radius `R` lie in `X` with the configurations related). These are used
for the settings of the charts of the cubes, the reblockings of the minimal sequences (`LAJRD*`).
* `SeqFacts`, `PBs_transport_seq`, `PBs_surj_inj_seq`, `PBQd_transport_seq`, `Qsd_transport_PB_seq`,
  `Rop_transport_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section SeqRD

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} [NeZero N] {G : GaugeGroup N}

/-- The hypotheses at the sites of `Ω` of the transports of the operators of the sequences `T`, `T'` themselves (as
`LocalFacts` for the local sequences). -/
def SeqFacts (τ : GridMap T T' n X) (U : Config N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T')) (R : ℕ) (y : Site (SequenceAverages.N0 T)) : Prop :=
  y ∈ X ∧ T'.toDomSeq.sc (τ.map y) = T.toDomSeq.sc y ∧
    T.toDomSeq.sc y ≤ T.mM + n + 1 ∧
    (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ X ∧ ∀ μ, U' μ (τ.map (ofs y w)) = U μ (ofs y w)) ∧
    2 * (half T.L (T.toDomSeq.sc y) : ℤ) + (radW (SequenceAverages.hS T) (T.toDomSeq.sc y) : ℤ) + 1 ≤
      (R : ℤ)

variable (hG : G.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
  {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
  (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
  (hBD : ∀ y ∈ Ω, InBD T'.toDomSeq T'.L Ω' (τ.map y) ↔ InBD T.toDomSeq T.L Ω y)

include hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B` under the transport on `Ω`.** -/
theorem PBs_transport_seq (w : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (PBs T hG Ω w) = PBs T' hG Ω' (τ.transportL Ω w) := by
  classical
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans ((PBs_apply' T hG Ω w y).trans
      (Eq.trans ?_ (PBs_apply' T' hG Ω' _ (τ.map y)).symm))
    by_cases hB : InBD T.toDomSeq T.L Ω y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true ((hBD y hy).2 hB)),
        τ.transportL_map_mem _ (hΩX hy) hy]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hB ((hBD y hy).1 h))]
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans
      (Eq.trans ?_ (PBs_apply' T' hG Ω' _ y').symm)
    exact (ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem h))).symm

include hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B` is injective on its range under the transport, and onto the range of `Π̃'_B`.** -/
theorem PBs_surj_inj_seq :
    (∀ w', PBs T' hG Ω' w' = w' → ∃ u, PBs T hG Ω u = u ∧ τ.transportL Ω u = w') ∧
      ∀ u, PBs T hG Ω u = u → τ.transportL Ω u = 0 → u = 0 := by
  classical
  refine ⟨fun w' hw' => ⟨PBs T hG Ω (fun x => w' (τ.map x)), PBs_idem T hG Ω _, ?_⟩, fun u hu h0 => ?_⟩
  · refine (PBs_transport_seq hG τ hΩX hΩmap hΩ' hBD _).trans ?_
    funext y'
    refine (PBs_apply' T' hG Ω' _ y').trans (Eq.trans ?_ (congrFun hw' y'))
    refine Eq.trans ?_ (PBs_apply' T' hG Ω' _ y').symm
    by_cases hB : InBD T'.toDomSeq T'.L Ω' y'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true hB)]
      obtain ⟨y, hy, rfl⟩ := hΩ' y' (InBD.mem hB)
      exact congrArg (piProj hG) (τ.transportL_map_mem (fun x : Site (SequenceAverages.N0 T) => w' (τ.map x))
        (hΩX hy) hy)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB), ite_eq_right_of_eq_false _ _ (eq_false hB)]
  · funext x
    by_cases hx : x ∈ Ω
    · exact (τ.transportL_map_mem u (hΩX hx) hx).symm.trans (congrFun h0 _)
    · refine (congrFun hu x).symm.trans ((PBs_apply' T hG Ω u x).trans ?_)
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hx (InBD.mem h))

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`Π̃_B Q'` under the transport on `Ω`**, on the functions supported in `Ω`. -/
theorem PBQd_transport_seq (R : ℕ) (hfac : ∀ y ∈ Ω, SeqFacts τ U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (u : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (hu : ∀ z, z ∉ Ω → u z = 0) :
    τ.transportL Ω (PBs T hG Ω (Qd T U u)) =
      PBs T' hG Ω' (Qd T' U' (τ.transportL Ω u)) := by
  classical
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    obtain ⟨hyX, hsc, hscn, hbox, hR⟩ := hfac y hy
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans ((PBs_apply' T hG Ω _ y).trans
      (Eq.trans ?_ (PBs_apply' T' hG Ω' _ (τ.map y)).symm))
    by_cases hB : InBD T.toDomSeq T.L Ω y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true ((hBD y hy).2 hB))]
      obtain ⟨-, -, -, hblk⟩ := τ.block_agree hk hL U U' hyX hsc hscn R hbox hR hRN hRN'
      refine congrArg (piProj hG) (τ.Qd_pt hk hL U U' u (τ.transportL Ω u) hyX hsc hscn R hbox hR hRN hRN'
        fun w hw => ?_).symm
      have hzX := (hblk w hw).1
      by_cases hz : ofs (bc T.toDomSeq y) w ∈ Ω
      · exact τ.transportL_map_mem u hzX hz
      · exact (τ.transportL_map_nmem u hzX hz).trans (hu _ hz).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hB ((hBD y hy).1 h))]
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans
      (Eq.trans ?_ (PBs_apply' T' hG Ω' _ y').symm)
    exact (ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem h))).symm

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`Q'^*` under the transport on `Ω`**, on the range of `Π̃_B`. -/
theorem Qsd_transport_PB_seq (R : ℕ) (hfac : ∀ y ∈ Ω, SeqFacts τ U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (hv : PBs T hG Ω v = v) :
    τ.transportL Ω (Qsd T U v) = Qsd T' U' (τ.transportL Ω v) := by
  classical
  have hJv : τ.transportL Ω v = PBs T' hG Ω' (τ.transportL Ω v) := by
    conv_lhs => rw [← hv]
    exact PBs_transport_seq hG τ hΩX hΩmap hΩ' hBD v
  funext y'
  by_cases hy' : y' ∈ Ω'
  · obtain ⟨y, hy, rfl⟩ := hΩ' y' hy'
    obtain ⟨hyX, hsc, hscn, hbox, hR⟩ := hfac y hy
    obtain ⟨hbX, -, -, -⟩ := τ.block_agree hk hL U U' hyX hsc hscn R hbox hR hRN hRN'
    refine (τ.transportL_map_mem _ (hΩX hy) hy).trans
      (τ.Qsd_pt hk hL U U' v (τ.transportL Ω v) hyX hsc hscn R hbox hR hRN hRN' ?_).symm
    by_cases hb : bc T.toDomSeq y ∈ Ω
    · exact τ.transportL_map_mem v hbX hb
    · refine (τ.transportL_map_nmem v hbX hb).trans ?_
      refine Eq.trans ?_ (congrFun hv _)
      exact ((PBs_apply' T hG Ω v _).trans
        (ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (InBD.mem h)))).symm
  · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).trans ?_
    refine Eq.trans ?_ (Qsd_apply T' U' _ y').symm
    have h0 : τ.transportL Ω v (bc T'.toDomSeq y') = 0 := by
      refine (congrFun hJv _).trans ((PBs_apply' T' hG Ω' _ _).trans ?_)
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hy' (InBD.mem_bc h))
    refine Eq.trans ?_ (congrArg (Ad _) h0).symm
    unfold Ad
    simp

include hk hL hΩX hΩmap hΩ' hBD in
/-- **`R_D = π_Ω - G'Q'^*(Q'G'²Q'^*)^{-1}_{Π_B}Q'G'` of the local sequences under the transport on `Ω`**, for scalar
Green functions `G'` carried by the transport and supported in `Ω`. -/
theorem Rop_transport_seq (R : ℕ) (hfac : ∀ y ∈ Ω, SeqFacts τ U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    {Gp : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {Gp' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hGp : ∀ g, τ.transportL Ω (Gp g) = Gp' (τ.transportL Ω g)) (hGs : ∀ g z, z ∉ Ω → Gp g z = 0)
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (Rop (SequenceOperators.piF0 hG Ω) (SFBounds.piB T hG Ω) Gp
        (SequenceOperators.Qpseq T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U)
        (SequenceOperators.QpseqStar T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U) g) =
      Rop (SequenceOperators.piF0 hG Ω') (SFBounds.piB T' hG Ω') Gp'
        (SequenceOperators.Qpseq T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U')
        (SequenceOperators.QpseqStar T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U')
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
  obtain ⟨hsurj, hinj⟩ := PBs_surj_inj_seq hG τ hΩX hΩmap hΩ' hBD
  refine (congrArg (τ.transportL Ω) (e (S := T) Ω U Gp g)).trans ((map_sub _ _ _).trans
    (Eq.trans ?_ (e (S := T') Ω' U' Gp' (τ.transportL Ω g)).symm))
  refine congrArg₂ (· - ·) (piF0_transport hG τ hΩX hΩmap hΩ' g) ?_
  exact Xop_transport_gen (τ.transportL Ω) (PB := PBs T hG Ω) (Gp := Gp) (Qs := Qsd T U)
    (Q := Qd T U) (PB' := PBs T' hG Ω') (Gp' := Gp') (Qs' := Qsd T' U')
    (Q' := Qd T' U') (PBs_idem T hG Ω) (PBs_idem T' hG Ω')
    (PBs_transport_seq hG τ hΩX hΩmap hΩ' hBD) hGp
    (fun g' => PBQd_transport_seq hG τ hk hL U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' _ (hGs g'))
    (fun v hv => Qsd_transport_PB_seq hG τ hk hL U U' hΩX hΩmap hΩ' hBD R hfac hRN hRN' v hv) hsurj hinj g

end SeqRD

end GridMaps
end CoreLean
