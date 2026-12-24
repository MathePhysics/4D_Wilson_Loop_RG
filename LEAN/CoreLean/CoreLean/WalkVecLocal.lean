/-
The local vector operator `G_□` at the walk configuration (BALABAN_CORE.tex, the bounds `eq:vector-local-values` in the
proof of `thm:walks` for `G`: `lem:cube-small-field`(iii) and `thm:propagators`(viii) for the local sequence): in the
frame of the cube, `𝐔 = (e^{i truncD B})^u` on the bonds which begin within the distance `1` of the Dirichlet domain,
so that `G_□(𝐔) = G_□((e^{i truncD B})^u)` (`GsD_local`, with the locality of the averages `Qpseq_local'`,
`Qseq_local'` for a wide domain), and the bounds of `G_□` at the gauge transform hold with the same numbers
(`Gs_bounds_sfG`), for the source `J = Ad_u(Ad_{u⁻¹}J)` whose norms are those of `Ad_{u⁻¹}J`.

* `GsD_frame`, `AdF1_inv_cancel`, `nsq_AdF1_inv`;
* `cube_vec_ops_U` (the values and the forward differences of `G_□J` at `𝐔`).
-/
module

public import CoreLean.WalkUnitsU
public import CoreLean.SFAssemblyGauge
public import CoreLean.SFLocalityOps

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The frame of `G_□`**: for a wide Dirichlet domain, `G_D` depends on the configuration only on the bonds which
begin within the distance `1` of the domain. -/
theorem GsD_frame [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l)
    {ΩD : Set (Site (SequenceAverages.N0 T))} (hW : WideDom T ΩD) {U V : Config N (SequenceAverages.N0 T)}
    (hUU : ∀ μ x, x ∈ nearD T ΩD → U μ x = V μ x) (aa : ℝ)
    (ha : ((SequenceAverages.a0 T : ℝ) : ℂ) ≠ 0) :
    GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha =
      GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V aa ΩD ha := by
  have hD : ∀ x, T.ef x ∈ T.Ω 1 → x ∈ ΩD := fun x hx => (hW.hwide x hx).1
  have hUD : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = V μ x := fun μ x hx _ => hUU μ x (mem_nearD_of_mem hx)
  exact GsD_local hG hUU (Qpseq_local' hRM hn hD hW hUD) (Qseq_local' hRM hn hD hW hUD) aa ha

lemma AdF1_inv_cancel {n : ℕ} (u : Site n → GLN) (J : Form1 N n) : AdF1 u (AdF1 (fun x => (u x)⁻¹) J) = J := by
  funext μ x
  show Ad (u x) (Ad (u x)⁻¹ (J μ x)) = J μ x
  have := Ad_inv_Ad (u x)⁻¹ (J μ x)
  rwa [inv_inv] at this

lemma nsq_AdF1_inv {n : ℕ} (u : Site n → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (J : Form1 N n) (x : Site n) : nsq (fun k => AdF1 (fun x => (u x)⁻¹) J k x) = nsq (fun k => J k x) := by
  unfold nsq
  refine Finset.sum_congr rfl fun k _ => ?_
  exact hs2_Ad_unitary (SupportCont.unitary_inv (hu x)) _
/-- **The local vector `G_□` at the walk configuration**: the values and the forward differences of `G_□J` for `J`
supported in a block, with the numbers of `Gs_bounds_sfG`. -/
theorem cube_vec_ops_U [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        r ≤ 4 → 2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) (r + 5)) U α α₁ →
          (∀ {y y' z : Site (SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom)},
            y ∈ detB (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq →
            y' ∈ detB (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq →
            z ∈ Blk (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq
              (((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y) y →
            ∀ {J : Fin 4 → Site (SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) → Mat} {F : ℝ},
              0 ≤ F →
              (∀ k x, ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^
                ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
              (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
              √(nsq fun k => GsD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hG (fun _ => True)
                  (fun W => LogM (W : Mat)) U 1 (cubeDir (S := S) hM hR hme heM (r := r) hq)
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne')
                  J k z) ≤
                SequenceAverages.a0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom ^ 2 *
                  (Cv (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N)
                    (CsV (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N
                      (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (18 * (S.L : ℝ) ^ 2 * (α + α₁))
                      (cDec (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N
                        (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (18 * (S.L : ℝ) ^ 2 * (α + α₁))
                        (etaW (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁)))
                        Cₜ Koₜ (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N)))
                    (864 * Real.sqrt 8 * N * ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^ 8) *
                    Real.exp (-(7 / 8 * (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N) *
                      (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.dF y y')) *
                    (((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^
                        (2 * ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y) * F +
                      ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^
                        ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y * 0))) := by
  obtain ⟨m0, hm0, a, KoW0, CW0, ha, hF⟩ := fine_ops_sfG G hGc hG hN hconn L hL
  obtain ⟨m1, hm1, a1, ha1, KoW, CW', Koₜ, Cₜ, hGs⟩ := Gs_bounds_sfG G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a a1, KoW, CW', Koₜ, Cₜ, lt_min ha ha1, ?_⟩
  intro S hM hR e m' r hme heM q hq hr he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS
  obtain ⟨B, u, huG, hBc, hUe, hval, hdiff⟩ := small_field_B G hG hα hα₁ hsum hS
  have hW := cubeDir_wide hM hR hme heM (r := r) hq he
  have hreg := regB hM hR hme heM (r := r) hq (by linarith) hval hdiff
  have hU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX B).gauge u μ x := fun μ x hx =>
    hUe μ x (near_mem_tcube hM hR hme heM hq hx
      (le_of_eq_of_le (dinf_self'' S x) (by norm_num)))
      (near_mem_tcube hM hR hme heM hq hx ((dinf_add_unit x μ).trans (by norm_num)))
  obtain ⟨hMC, -, -, -, -, -⟩ := hF (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL (le_trans (le_max_left _ _) hm)
    hRe B (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW hreg (by positivity)
    (hsa.trans (min_le_left _ _)) hBc u huG U hU
  have hUU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
        (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u μ x := fun μ x hx => by
    rw [hU μ x hx]; unfold Config.gauge cfgX truncD; split_ifs
    rfl
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hfr := GsD_frame hG (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hMC.hRM2' hMC.hn hW hUU 1
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne')
  obtain ⟨hval', -⟩ := hGs (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL (le_trans (le_max_right _ _) hm) hRe B
    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW.hwide hreg (by positivity)
    (hsa.trans (min_le_right _ _)) hBc u huG
  intro y y' z hy hy' hz J F hF hJs hJb
  have key := hval' hy hy' hz (J := AdF1 (fun x => (u x)⁻¹) J) (K := 0) hF le_rfl
    (fun k x hx => by show Ad (u x)⁻¹ (J k x) = 0; rw [hJs k x hx]; simp [Ad])
    (fun μ k x _ => rfl) (fun x => (nsq_AdF1_inv u hu J x).le.trans (hJb x))
    (fun μ x => by simp [nsq, hs2, ntr])
  have e : AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) u
      (AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (fun x => (u x)⁻¹) J) + DsUc ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
      (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u)
        (fun i => AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) u ((0 : Fin 4 → Fin 4 → Site (SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom)
          → Mat) i)) = J := by
    funext μ x
    have e1 : AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) u
        (AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (fun x => (u x)⁻¹) J) μ x =
        J μ x := by
      show Ad (u x) (Ad (u x)⁻¹ (J μ x)) = J μ x
      have := Ad_inv_Ad (u x)⁻¹ (J μ x)
      rwa [inv_inv] at this
    rw [Pi.add_apply, Pi.add_apply, e1]
    simp [AdF1, DsUc, Dbw, Ad]
  rw [e] at key
  rw [hfr]
  exact key

end WalkLocal
end CoreLean

end
