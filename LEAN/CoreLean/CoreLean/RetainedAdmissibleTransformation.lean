import CoreLean.RetainedInteriorParentChain
import CoreLean.RetainedAdmissibleReal
import CoreLean.AxialGaugeHolo
import CoreLean.AxialGaugeII
import CoreLean.RelativeAverageLevelsLocal
import CoreLean.RelativeAverageLocal
import CoreLean.SFAnalytic

/-! The fine-lattice admissible representative of a field in Section 8. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage PairConcrete
open LatticePaths BlockPaths RetainedInteriorParentChain Set AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The determining point whose block contains a fine point. -/
def determiningBlockOfFine (S : SeqDom) (x : Fine[S]) : BPt S :=
  let h := (S.blocks_partition_fine (S.ef_mem_TL0 x)).exists
  ⟨h.choose, h.choose_spec.1⟩

lemma mem_determiningBlockOfFine (S : SeqDom) (x : Fine[S]) :
    S.ef x ∈ S.Δy (determiningBlockOfFine S x).val :=
  (S.blocks_partition_fine (S.ef_mem_TL0 x)).exists.choose_spec.2

lemma determiningBlockOfFine_eq (S : SeqDom) (x : Fine[S]) (p : BPt S)
    (hp : S.ef x ∈ S.Δy p.val) : determiningBlockOfFine S x = p := by
  apply Subtype.ext
  obtain ⟨q, _, hq⟩ := S.blocks_partition_fine (S.ef_mem_TL0 x)
  exact (hq _ ⟨(determiningBlockOfFine S x).property, mem_determiningBlockOfFine S x⟩).trans
    (hq _ ⟨p.property, hp⟩).symm

private lemma levelPoint_injective (S : SeqDom) (j : ℕ) :
    Function.Injective (levelPoint S j) := by
  apply emb_injective S.Lpos
  simp only [nn, ← L_eq]

lemma parent_of_child (S : SeqDom) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (d : Fin 4 → ℤ) (hd : AxialReference.InM (hS S) d) :
    parent S j (ofs (embedSite[S] j y) d) = y := by
  let x := ofs (embedSite[S] j y) d
  have hj' := Nat.succ_le_of_lt hj
  have hT := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.le x)
  obtain ⟨q, _, hUnique⟩ := S.unique_cell hj' hT
  have h₁ := hUnique (levelPoint S (j + 1) (parent S j x))
    ⟨levelPoint_mem_lattice S hj' _, parent_cell S hj x⟩
  have h₂ := hUnique (levelPoint S (j + 1) y)
    ⟨levelPoint_mem_lattice S hj' _, child_mem_parent_cell S hj y d hd⟩
  exact levelPoint_injective S (j + 1) (h₁.trans h₂.symm)

/-- The offset of a finer point from its parent, as an index of the block. -/
def parentCoordinate (S : SeqDom) (j : ℕ) (x : Level[S,j]) : Pts (hS S) :=
  if hj : j < S.k then
    (offP_surj (hS S) (parent_offset S hj x).choose_spec.1).choose
  else ctr (hS S)

lemma parentCoordinate_eq_ofs (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Level[S,j]) :
    x = ofs (embedSite[S] j (parent S j x)) (offP (hS S) (parentCoordinate S j x)) := by
  let h := parent_offset S hj x
  have he : offP (hS S) (parentCoordinate S j x) = h.choose := by
    rw [parentCoordinate, dite_eq_left hj]
    exact (offP_surj (hS S) h.choose_spec.1).choose_spec
  rw [he]
  exact h.choose_spec.2

lemma parentCoordinate_child (S : SeqDom) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (x : Pts (hS S)) :
    parentCoordinate S j (ofs (embedSite[S] j y) (offP (hS S) x)) = x := by
  let z := embedSite[S] j y
  let w := ofs z (offP (hS S) x)
  have hPar : parent S j w = y := parent_of_child S hj y _ (offP_inM _ _)
  have he := parentCoordinate_eq_ofs S hj w
  rw [hPar] at he
  change ofs z (offP (hS S) x) = ofs z (offP (hS S) (parentCoordinate S j w)) at he
  have hn : 2 * hS S + 1 ≤ nn (hS S) S.mT S.k j := by
    rw [nn_succ _ _ _ _ hj]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have hOK (p : Pts (hS S)) :
      ∀ ν, -(hS S : ℤ) ≤ offP (hS S) p ν ∧
        offP (hS S) p ν ≤ (nn (hS S) S.mT S.k j : ℤ) - 1 - hS S := by
    intro ν
    have hr := offP_inM (hS S) p ν
    have hn' : 2 * (hS S : ℤ) + 1 ≤ nn (hS S) S.mT S.k j := by exact_mod_cast hn
    exact ⟨hr.1, by linarith [hr.2]⟩
  apply offP_inj
  calc
    _ = AxialReference.rep z (hS S) (ofs z (offP (hS S) (parentCoordinate S j w))) :=
      (rep_ofs z (hS S) (hOK _)).symm
    _ = _ := by rw [← he, rep_ofs z (hS S) (hOK x)]

private lemma stair_at_zero {n : ℕ} [NeZero n] (z : Site n) (l : List (Fin 4)) (v : Fin 4 → ℤ) :
    stair z 0 l v = [] := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp [stair_cons, segZ_zero, ih]

/-- At the centre itself both transport rules give the identity. -/
lemma blockTransport_at_centre (t : TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (y : Site n) (h : ℕ) : blockTransport t V y h (ctr h) = 1 := by
  have hHol (Γ : Ords (offP h (ctr h))) : holG V y h (ctr h) Γ = 1 := by
    change V.hol (stair y (offP h (ctr h)) (ordG h (ctr h) Γ) 0) = 1
    rw [offP_ctr, stair_at_zero, hol_nil]
  cases t with
  | axial => exact hHol _
  | mean =>
    have he : expsG V y h (ctr h) = 0 := by
      funext i
      simp [expsG, hHol, AxialReference.LogM_one]
    change MeanTransports.mean (expsG V y h (ctr h)) (holG V y h (ctr h) (firstG h (ctr h))) = 1
    rw [he, hHol (firstG h (ctr h))]
    have hm : MeanTransports.meanV (0 : Fin (nG h (ctr h)) → Matrix (Fin N) (Fin N) ℂ) = 0 :=
      meanV_zero (card_ords_pos (offP h (ctr h)))
    simp [MeanTransports.mean, hm]

/-- The transports from the parent of a site, in its block coordinates. -/
def transportFromParent (S : SeqDom) (t : TransportRule) (W : Cfg[S])
    (j : ℕ) (x : Level[S,j]) : GLN :=
  blockTransport t (averaged S W j) (embedSite[S] j (parent S j x)) (hS S)
    (parentCoordinate S j x)

/-- The downward recursion in a single determining block. The top value
is the inverse of the canonical site factor of that block. -/
def admissibleBlockRepresentative (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) : ∀ j, Level[S,j] → GLN :=
  Axial.rep p.val.1 (parent S)
    (fun _ _ => ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
    (transportFromParent S t U₀) (transportFromParent S t W)

/-- The fine-lattice transformation assembled from its determining blocks. -/
def admissibleTransformation (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]) (x : Fine[S]) : GLN :=
  admissibleBlockRepresentative S t U₀ W (determiningBlockOfFine S x) 0 x

/-- The local covariance domain for all transports along the determining chains. -/
def AdmissibleTransformationDomain (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    AdmissibleTransportDomain S t U₀ W u j y

def AdmissibleTransformationCovariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    AdmissibleTransportCovariant S t U₀ W u j y

lemma admissibleTransformationCovariant_of_domain (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) (hDomain : AdmissibleTransformationDomain S t U₀ W u) :
    AdmissibleTransformationCovariant S t U₀ W u :=
  fun p j hj y hy => admissibleTransportCovariant_of_domain S t U₀ W u j y (hDomain p j hj y hy)

/-- The admissible representative satisfies the axial equations, has
trivial averaged transformation on the determining set, and lies in the
domain of the mean-transport covariance identities. -/
def IsAdmissibleRepresentative (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (u : Fine[S] → GLN) : Prop :=
  InAxialGauge S t U₀ (W.gauge u) ∧ Admissible S t U₀ u ∧
    AdmissibleTransformationDomain S t U₀ W u

private lemma cell_self (S : SeqDom) (j : ℕ) (x : Tor (ellT S.L S.mT)) :
    x ∈ Δ S.L S.k S.mT j x := by
  rw [Δ, mem_cell, sub_self, norm_zero]
  exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)

private lemma cell_refinement_at (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k)
    {x y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL J) (hxy : x ∈ Δ S.L S.k S.mT J y) :
    ∃ z ∈ S.TL j, x ∈ Δ S.L S.k S.mT j z ∧ Δ S.L S.k S.mT j z ⊆ Δ S.L S.k S.mT J y := by
  induction J generalizing y with
  | zero =>
    have he : j = 0 := by omega
    subst j
    exact ⟨y, hy, hxy, Subset.rfl⟩
  | succ J ih =>
    by_cases he : j = J + 1
    · subst j
      exact ⟨y, hy, hxy, Subset.rfl⟩
    · rw [Δ_eq_iUnion S.L_odd (by omega) hJ hy, Nat.add_sub_cancel] at hxy
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxy
      have hzT : z ∈ S.TL J := by simpa [Bn] using hz.2
      obtain ⟨w, hw, hxw, hSub⟩ := ih (by omega) (by omega) hzT hxz
      exact ⟨w, hw, hxw, hSub.trans (S.Δ_subset_succ (y := z) (w := y) hJ hzT hy hz.1)⟩

private lemma fine_point_mem_lattice (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    levelPoint S j x ∈ S.TL 0 := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj x)

lemma block_contains_cell (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1)
    (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    Δ S.L S.k S.mT j (levelPoint S j x) ⊆ Δ S.L S.k S.mT p.val.1 p.val.2 := by
  have hjk := hj.trans p.property.1
  obtain ⟨z, hz, hxz, hSub⟩ :=
    cell_refinement_at S hj p.property.1 p.property.2.1.2 (S.mem_Δy.mp hx).1
  obtain ⟨w, _, hUnique⟩ := S.unique_cell hjk (fine_point_mem_lattice S hjk x)
  have h₁ := hUnique (levelPoint S j x) ⟨levelPoint_mem_lattice S hjk x, cell_self S _ _⟩
  have h₂ := hUnique z ⟨hz, hxz⟩
  rwa [h₁.trans h₂.symm]

lemma parent_mem_determining_block (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    levelPoint S (j + 1) (parent S j x) ∈ S.Δy p.val := by
  have hjk := hj.trans_le p.property.1
  have hA := parent_cell S hjk x
  obtain ⟨z, hz, hxz, hSub⟩ :=
    cell_refinement_at S hj.succ_le p.property.1 p.property.2.1.2 (S.mem_Δy.mp hx).1
  obtain ⟨w, _, hUnique⟩ := S.unique_cell hjk.succ_le (fine_point_mem_lattice S hjk.le x)
  have hZ := hUnique z ⟨hz, hxz⟩
  have hPar := hUnique (levelPoint S (j + 1) (parent S j x))
    ⟨levelPoint_mem_lattice S hjk.succ_le _, hA⟩
  refine S.mem_Δy.mpr ⟨?_, fine_point_mem_lattice S hjk.succ_le _⟩
  rw [hPar.trans hZ.symm]
  exact hSub (cell_self S _ _)

/-- Agreement of the positive bond values with both endpoints inside
one determining block, at the specified lattice level. -/
def AgreesOnDeterminingBlock (S : SeqDom) (p : BPt S) (j : ℕ)
    (V V' : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ x, levelPoint S j x ∈ S.Δy p.val →
    levelPoint S j (x + unit _ μ) ∈ S.Δy p.val → V μ x = V' μ x

lemma bm_mem_determining_block (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (x : Level[S,j]) (hx : Bm (embedSite[S] j y) (hS S) x) :
    levelPoint S j x ∈ S.Δy p.val := by
  have hjk := hj.trans_le p.property.1
  have hCell := child_mem_parent_cell S hjk y _ hx
  rw [StraightExtension.ofs_rep] at hCell
  exact S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy) hCell, fine_point_mem_lattice S hjk.le x⟩

lemma bp_is_next_bm (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (y : Level[S,j + 1]) (μ : Fin 4)
    (x : Level[S,j]) (hx : Bp (embedSite[S] j y) (hS S) μ x) :
    Bm (embedSite[S] j (y + unit _ μ)) (hS S) x := by
  let z := embedSite[S] j y
  let h := hS S
  let shift : Fin 4 → ℤ := Pi.single μ ((2 * h + 1 : ℕ) : ℤ)
  let d := AxialReference.rep z h x - shift
  have hd : InM h d := by
    intro ν
    by_cases he : ν = μ
    · subst ν
      have hq : (h : ℤ) + 1 ≤ AxialReference.rep z h x μ ∧
          AxialReference.rep z h x μ ≤ 3 * h + 1 := (hx μ).2 rfl
      change -(h : ℤ) ≤ AxialReference.rep z h x μ - shift μ ∧
        AxialReference.rep z h x μ - shift μ ≤ h
      simp only [shift, Pi.single_eq_same]
      push_cast
      omega
    · exact (by simpa [d, shift, Pi.single_eq_of_ne he] using (hx ν).1 he)
  have hloc : x = ofs (ofs z shift) d := by
    rw [ofs_ofs, show shift + d = AxialReference.rep z h x by dsimp [d]; abel,
      StraightExtension.ofs_rep]
  have hUp : ofs z shift = embedSite[S] j (y + unit _ μ) :=
    SFCov.ofs_up_single (hS S) S.mT S.k j hj y μ
  rw [hloc]
  exact hUp ▸ bm_ofs hSize hd

lemma one_step_average_congr_on_determining_block (S : SeqDom) (p : BPt S)
    {j : ℕ} (hj : j < p.val.1) (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {V V' : Config N (nn (hS S) S.mT S.k j)} (hVV : AgreesOnDeterminingBlock S p j V V') :
    AgreesOnDeterminingBlock S p (j + 1)
      (Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j V)
      (Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j V') := by
  intro μ y hy hy'
  rw [Mcfg_LogM, Mcfg_LogM]
  have hjk := hj.trans_le p.property.1
  have hMem (x : Level[S,j]) (hx : Bm (embedSite[S] j y) (hS S) x ∨
      Bp (embedSite[S] j y) (hS S) μ x) : levelPoint S j x ∈ S.Δy p.val := by
    rcases hx with hx | hx
    · exact bm_mem_determining_block S p hj y hy x hx
    · exact bm_mem_determining_block S p hj (y + unit _ μ) hy' x (bp_is_next_bm S hjk hSize y μ x hx)
  exact avgM_local hSize fun ν x hx hx' => hVV ν x (hMem x hx) (hMem _ hx')

/-- The actual averaged field on the bonds of a determining block is
computed using only the original bonds in that block. -/
theorem averaged_congr_on_determining_block (S : SeqDom) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {W W' : Cfg[S]} (hWW : AgreesOnDeterminingBlock S p 0 W W') :
    ∀ j ≤ p.val.1, AgreesOnDeterminingBlock S p j (averaged S W j) (averaged S W' j) := by
  intro j
  induction j with
  | zero => exact fun _ => hWW
  | succ j ih =>
    intro hj
    exact one_step_average_congr_on_determining_block S p (Nat.lt_of_succ_le hj)
      (hSize j (Nat.lt_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))

theorem blockTransport_congr_on_block (t : TransportRule) {n : ℕ} [NeZero n]
    {V V' : Config N n} {y : Site n} {h : ℕ} (hn : 4 * h + 2 ≤ n)
    (hVV : ∀ μ z, Bm y h z → Bm y h (z + unit _ μ) → V μ z = V' μ z)
    (x : Pts h) :
    blockTransport t V y h x = blockTransport t V' y h x := by
  cases t with
  | mean => exact trans_local hn hVV x
  | axial =>
    let Γ := ordG h x (suppOrd h x)
    have hNd : Γ.Nodup := (ordG_perm h x _).nodup_iff.2 (by decide)
    change V.hol (stair y (offP h x) Γ 0) = V'.hol (stair y (offP h x) Γ 0)
    refine StraightExtension.hol_congr_of _ fun b hb => ?_
    obtain ⟨hs, he⟩ := stair_in_block hn (offP_inM h x) Γ hNd b hb
    exact val_eq_of_pos hVV b hs he

/-- Both transport rules on a chain read only the initial field
restricted to the determining block. -/
theorem averaged_transport_congr_on_determining_block (S : SeqDom) (t : TransportRule)
    (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {W W' : Cfg[S]} (hWW : AgreesOnDeterminingBlock S p 0 W W')
    {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (x : Pts (hS S)) :
    blockTransport t (averaged S W j) (embedSite[S] j y) (hS S) x =
      blockTransport t (averaged S W' j) (embedSite[S] j y) (hS S) x := by
  refine blockTransport_congr_on_block t (hSize j hj) (fun μ z hz hz' => ?_) x
  exact averaged_congr_on_determining_block S p hSize hWW j hj.le μ z
    (bm_mem_determining_block S p hj y hy z hz) (bm_mem_determining_block S p hj y hy _ hz')

/-- The transport from the physical parent is determined by the original
bonds in the same determining block. -/
theorem transportFromParent_congr_on_determining_block (S : SeqDom) (t : TransportRule)
    (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {W W' : Cfg[S]} (hWW : AgreesOnDeterminingBlock S p 0 W W')
    {j : ℕ} (hj : j < p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    transportFromParent S t W j x = transportFromParent S t W' j x :=
  averaged_transport_congr_on_determining_block S t p hSize hWW hj (parent S j x)
    (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)

/-- The normalized fields and the site factors in one determining block
depend only on the positive fine bonds of the two fields in that block. -/
theorem admissibleFactorData_congr_on_determining_block (S : SeqDom) (t : TransportRule)
    (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ U₀' W W' : Cfg[S]}
    (hUU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hWW : AgreesOnDeterminingBlock S p 0 W W') :
    let F := admissibleFactorData S t U₀ W
    let F' := admissibleFactorData S t U₀' W'
    ∀ j ≤ p.val.1,
      AgreesOnDeterminingBlock S p j (F j).1 (F' j).1 ∧
      ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val → (F j).2 y = (F' j).2 y := by
  intro F F' j
  induction j with
  | zero => exact fun _ => ⟨hWW, fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    have hjk := hlt.trans_le p.property.1
    obtain ⟨hField, hFactor⟩ := ih hlt.le
    let r := admissibleStepFactor S t U₀ j (F j).1
    let r' := admissibleStepFactor S t U₀' j (F' j).1
    have hStep (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
        r y = r' y := by
      have hT := blockTransport_congr_on_block t (hSize j hlt) (fun μ z hz hz' =>
        hField μ z (bm_mem_determining_block S p hlt y hy z hz)
          (bm_mem_determining_block S p hlt y hy _ hz'))
      have hT₀ := averaged_transport_congr_on_determining_block S t p hSize hUU hlt y hy
      dsimp only [r, r', admissibleStepFactor]
      simp only [hT, hT₀]
    have hAvg := one_step_average_congr_on_determining_block S p hlt (hSize j hlt) hField
    refine ⟨?_, ?_⟩
    · intro μ y hy hy'
      let next := Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j
      have he : next (F j).1 μ y = next (F' j).1 μ y := hAvg μ y hy hy'
      change ((next (F j).1).gauge (fun w => (r w)⁻¹)) μ y =
        ((next (F' j).1).gauge (fun w => (r' w)⁻¹)) μ y
      simp only [Config.gauge, hStep y hy, hStep (y + unit _ μ) hy', he]
    · intro y hy
      have hy₀ : levelPoint S j (embedSite[S] j y) ∈ S.Δy p.val := by rwa [levelPoint_up S hjk]
      change (F j).2 (embedSite[S] j y) * r y = (F' j).2 (embedSite[S] j y) * r' y
      rw [hFactor _ hy₀, hStep y hy]

private lemma blockRep_centre (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1]) :
    admissibleBlockRepresentative S t U₀ W p j (embedSite[S] j y) =
      admissibleBlockRepresentative S t U₀ W p (j + 1) y := by
  have hjk := hj.trans_le p.property.1
  have hp : parent S j (embedSite[S] j y) = y := by
    have hd : AxialReference.InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
    simpa only [ofs_zero] using parent_of_child S hjk y 0 hd
  have hc : parentCoordinate S j (embedSite[S] j y) = ctr (hS S) := by
    simpa only [offP_ctr, ofs_zero] using parentCoordinate_child S hjk y (ctr (hS S))
  simp only [admissibleBlockRepresentative]
  rw [Axial.rep_of_lt hj]
  simp only [transportFromParent, hp, hc, blockTransport_at_centre, _root_.inv_one, one_mul, mul_one]

private lemma blockRep_at_fine_embedding (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j]) :
    admissibleBlockRepresentative S t U₀ W p 0 (liftSite[S] j y) =
      admissibleBlockRepresentative S t U₀ W p j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [SFCov.ups]
    rw [ih (Nat.le_of_succ_le hj), blockRep_centre S t U₀ W p (Nat.lt_of_succ_le hj) y]

/-- The assembled transformation agrees with the recursion at every
lattice point of the block. -/
theorem admissibleTransformation_on_block (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j ≤ p.val.1) (y : Level[S,j])
    (hy : levelPoint S j y ∈ S.Δy p.val) :
    admissibleTransformation S t U₀ W (liftSite[S] j y) =
      admissibleBlockRepresentative S t U₀ W p j y := by
  have hmem : S.ef (liftSite[S] j y) ∈ S.Δy p.val := by
    change levelPoint S 0 (liftSite[S] j y) ∈ _
    rw [levelPoint_ups S (hj.trans p.property.1)]
    exact hy
  rw [admissibleTransformation, determiningBlockOfFine_eq S _ _ hmem]
  exact blockRep_at_fine_embedding S t U₀ W p hj y

lemma determining_centre_mem (S : SeqDom) (p : BPt S) :
    levelPoint S p.val.1 (crd S p.val.1 p.val.2) ∈ S.Δy p.val := by
  rw [levelPoint_crd S p.property.1 p.property.2.1.2]
  exact S.mem_Δy.mpr ⟨cell_self S _ _, SFBounds.T_zero_of_mem S p.property.2.1.2⟩

/-- The value of the transformation at a determining point is the
inverse of the accumulated site factor. -/
theorem admissibleTransformation_top (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) :
    admissibleTransformation S t U₀ W (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) =
      ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹ := by
  rw [admissibleTransformation_on_block S t U₀ W p le_rfl _ (determining_centre_mem S p)]
  rw [admissibleBlockRepresentative, Axial.rep_of_ge (le_refl p.val.1)]

/-- The literal chain recursion at a finer site of a determining block. -/
theorem admissibleTransformation_chainRecursion (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (x : Pts (hS S)) :
    let u := admissibleTransformation S t U₀ W
    let z := embedSite[S] j y
    u (liftSite[S] j (ofs z (offP (hS S) x))) =
      (blockTransport t (averaged S U₀ j) z (hS S) x)⁻¹ * u (liftSite[S] (j + 1) y) *
        blockTransport t (averaged S W j) z (hS S) x := by
  intro u z
  have hjk := hj.trans_le p.property.1
  let w := ofs z (offP (hS S) x)
  have hw : levelPoint S j w ∈ S.Δy p.val :=
    S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
      (child_mem_parent_cell S hjk y _ (offP_inM _ _)), fine_point_mem_lattice S hjk.le _⟩
  have hU := admissibleTransformation_on_block S t U₀ W p hj.le w hw
  have hV := admissibleTransformation_on_block S t U₀ W p hj.succ_le y hy
  change u (liftSite[S] j w) = _ at hU
  change u (liftSite[S] (j + 1) y) = _ at hV
  rw [hU, hV]
  simp only [admissibleBlockRepresentative]
  rw [Axial.rep_of_lt hj]
  simp only [transportFromParent, show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
    show parentCoordinate S j w = x from parentCoordinate_child S hjk y x]
  rfl

private theorem admissibleTransformation_axial_of_covariant
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hCov : AdmissibleTransformationCovariant S t U₀ W (admissibleTransformation S t U₀ W)) :
    InAxialGauge S t U₀ (W.gauge (admissibleTransformation S t U₀ W)) := by
  intro p j hj y hy x
  have hjk := hj.trans_le p.property.1
  let u := admissibleTransformation S t U₀ W
  let z := embedSite[S] j y
  let w := ofs z (offP (hS S) x)
  have hw : levelPoint S j w ∈ S.Δy p.val :=
    S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
      (child_mem_parent_cell S hjk y _ (offP_inM _ _)), fine_point_mem_lattice S hjk.le _⟩
  have huY := admissibleTransformation_on_block S t U₀ W p hj.succ_le y hy
  have huW := admissibleTransformation_on_block S t U₀ W p hj.le w hw
  have hEq : averaged S (W.gauge u) j = (averaged S W j).gauge (u ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ W u j hjk.le
  change blockTransport t (averaged S (W.gauge u) j) z (hS S) x =
    blockTransport t (averaged S U₀ j) z (hS S) x
  rw [hEq, (hCov p j hj y hy).1 x]
  change u (liftSite[S] (j + 1) y) * blockTransport t (averaged S W j) z (hS S) x *
    (u (liftSite[S] j w))⁻¹ = _
  change u (liftSite[S] (j + 1) y) = _ at huY
  change u (liftSite[S] j w) = _ at huW
  rw [huY, huW]
  have h := Axial.rep_axial (p := parent S)
    (top := fun _ _ => ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
    (a := transportFromParent S t U₀) (b := transportFromParent S t W) hj w
  simp only [transportFromParent, show parent S j w = y from parent_of_child S hjk y _ (offP_inM _ _),
    show parentCoordinate S j w = x from parentCoordinate_child S hjk y x] at h
  exact h

/-- The canonical recursion satisfies the two defining equations whenever
the relevant transport operations commute with their gauge transformations. -/
theorem admissibleTransformation_spec_of_covariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hCov : AdmissibleTransformationCovariant S t U₀ W (admissibleTransformation S t U₀ W)) :
    InAxialGauge S t U₀ (W.gauge (admissibleTransformation S t U₀ W)) ∧
      Admissible S t U₀ (admissibleTransformation S t U₀ W) := by
  have hAx := admissibleTransformation_axial_of_covariant S t U₀ W hCov
  refine ⟨hAx, ?_⟩
  intro p
  rw [averagedGauge_eq_siteFactor_onBlock_of_covariant S t U₀ W _ p (hAx p) (hCov p),
    admissibleTransformation_top S t U₀ W p, inv_mul_cancel]

/-- The recursive fine transformation on the quantitative covariance domain. -/
theorem admissibleTransformation_spec (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hDomain : AdmissibleTransformationDomain S t U₀ W (admissibleTransformation S t U₀ W)) :
    IsAdmissibleRepresentative S t U₀ W (admissibleTransformation S t U₀ W) := by
  have h := admissibleTransformation_spec_of_covariant S t U₀ W
    (admissibleTransformationCovariant_of_domain S t U₀ W _ hDomain)
  exact ⟨h.1, h.2, hDomain⟩

lemma at_top_eq_centre (S : SeqDom) (p : BPt S) (y : Level[S,p.val.1])
    (hy : levelPoint S p.val.1 y ∈ S.Δy p.val) : y = crd S p.val.1 p.val.2 := by
  obtain ⟨_, _, hUnique⟩ := S.unique_cell p.property.1 (S.mem_Δy.mp hy).2
  have h₁ := hUnique (levelPoint S p.val.1 y)
    ⟨levelPoint_mem_lattice S p.property.1 y, cell_self S _ _⟩
  have h₂ := hUnique p.val.2 ⟨p.property.2.1.2, (S.mem_Δy.mp hy).1⟩
  apply levelPoint_injective S p.val.1
  rw [levelPoint_crd S p.property.1 p.property.2.1.2]
  exact h₁.trans h₂.symm

private theorem representative_matches_recursion (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (v : Fine[S] → GLN) (hAx : InAxialGauge S t U₀ (W.gauge v))
    (hCov : AdmissibleTransformationCovariant S t U₀ W v) (p : BPt S)
    (hTop : v (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) =
      ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
    (j : ℕ) (hj : j ≤ p.val.1) (y : Level[S,j]) (hy : levelPoint S j y ∈ S.Δy p.val) :
    v (liftSite[S] j y) = admissibleBlockRepresentative S t U₀ W p j y := by
  let P := fun j => ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    v (liftSite[S] j x) = admissibleBlockRepresentative S t U₀ W p j x
  refine Nat.decreasingInduction' (motive := P) ?_ hj ?_ y hy
  · intro l hl _ ih x hx
    have hlk := hl.trans_le p.property.1
    let z := parent S l x
    let w := parentCoordinate S l x
    have hz : levelPoint S (l + 1) z ∈ S.Δy p.val := parent_mem_determining_block S p hl x hx
    have hRec := axialGauge_chainRecursion_of_covariant S t U₀ W v hlk z w (hCov p l hl z hz).1
      (hAx p l hl z hz w)
    have he : x = ofs (embedSite[S] l z) (offP (hS S) w) := parentCoordinate_eq_ofs S hlk x
    rw [← he, ih z hz] at hRec
    have hLocal := Axial.rep_of_lt (X := fun i => Level[S,i]) (j := p.val.1) (p := parent S)
      (top := fun _ _ => ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
      (a := transportFromParent S t U₀) (b := transportFromParent S t W) hl x
    exact hRec.trans hLocal.symm
  · intro x hx
    have he := at_top_eq_centre S p x hx
    subst x
    refine hTop.trans ?_
    symm
    unfold admissibleBlockRepresentative
    rw [Axial.rep_of_ge (le_refl p.val.1)]

/-- Any representative satisfying the two defining equations and transport
covariance agrees with the canonical recursion. -/
theorem admissibleTransformation_unique_of_covariant (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (v : Fine[S] → GLN) (hAx : InAxialGauge S t U₀ (W.gauge v)) (hAdm : Admissible S t U₀ v)
    (hCov : AdmissibleTransformationCovariant S t U₀ W v) :
    v = admissibleTransformation S t U₀ W := by
  funext x
  let p := determiningBlockOfFine S x
  have ht := averagedGauge_eq_siteFactor_onBlock_of_covariant S t U₀ W v p (hAx p) (hCov p)
  rw [hAdm p] at ht
  have hTop := eq_inv_of_mul_eq_one_left ht.symm
  exact representative_matches_recursion S t U₀ W v hAx hCov p hTop 0 (Nat.zero_le _)
    x (mem_determiningBlockOfFine S x)

theorem admissibleTransformation_unique (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (v : Fine[S] → GLN) (hv : IsAdmissibleRepresentative S t U₀ W v) :
    v = admissibleTransformation S t U₀ W :=
  admissibleTransformation_unique_of_covariant S t U₀ W v hv.1 hv.2.1
    (admissibleTransformationCovariant_of_domain S t U₀ W v hv.2.2)

/-- There is exactly one representative with the axial equations and
trivial averaged transformation on the determining set, wherever the
mean-transport covariance identities for the constructed transformation apply. -/
theorem existsUnique_admissibleTransformation (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hDomain : AdmissibleTransformationDomain S t U₀ W (admissibleTransformation S t U₀ W)) :
    ∃! u : Fine[S] → GLN, IsAdmissibleRepresentative S t U₀ W u :=
  ⟨_, admissibleTransformation_spec S t U₀ W hDomain, admissibleTransformation_unique S t U₀ W⟩

def maskBlockTransport (S : SeqDom) (t : TransportRule) (W : Cfg[S])
    (p : BPt S) (j : ℕ) (x : Level[S,j]) : GLN := by
  classical
  exact if j < p.val.1 ∧ levelPoint S j x ∈ S.Δy p.val then transportFromParent S t W j x else 1

private lemma blockRep_mask (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (p : BPt S) (j : ℕ) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    admissibleBlockRepresentative S t U₀ W p j x =
      Axial.rep p.val.1 (parent S)
        (fun _ _ => ((admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹)
        (maskBlockTransport S t U₀ p) (maskBlockTransport S t W p) j x := by
  unfold admissibleBlockRepresentative
  refine Axial.rep_local _ _ _ _ _ _ _ _
    (fun j => {x | levelPoint S j x ∈ S.Δy p.val})
    (fun _ hj x hx => parent_mem_determining_block S p hj x hx) ?_ ?_ _ _ hx
  · intro j hj y hy
    have hy' : levelPoint S j y ∈ S.Δy p.val := hy
    simp only [maskBlockTransport, ite_eq_left (And.intro hj hy'), and_self]
  · intros; rfl

/-- Along a determining block the fine representative depends only on
its top factor and the two transport families on the chains. -/
theorem admissibleTransformation_congr_of_block_data (S : SeqDom) (t : TransportRule)
    (U₀ W U₀' W' : Cfg[S]) (p : BPt S)
    (hTop : (admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2) =
      (admissibleFactorData S t U₀' W' p.val.1).2 (crd S p.val.1 p.val.2))
    (hData : ∀ j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
      transportFromParent S t U₀ j x = transportFromParent S t U₀' j x ∧
      transportFromParent S t W j x = transportFromParent S t W' j x)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    admissibleTransformation S t U₀ W x = admissibleTransformation S t U₀' W' x := by
  have hx' : levelPoint S 0 x ∈ S.Δy p.val := hx
  have h₀ := admissibleTransformation_on_block S t U₀ W p (Nat.zero_le _) x hx'
  have h₁ := admissibleTransformation_on_block S t U₀' W' p (Nat.zero_le _) x hx'
  change admissibleTransformation S t U₀ W x = _ at h₀
  change admissibleTransformation S t U₀' W' x = _ at h₁
  rw [h₀, h₁]
  unfold admissibleBlockRepresentative
  exact Axial.rep_local _ _ _ _ _ _ _ _
    (fun j => {x | levelPoint S j x ∈ S.Δy p.val})
    (fun _ hj x hx => parent_mem_determining_block S p hj x hx) hData
    (fun _ _ _ _ => congrArg Inv.inv hTop) 0 x hx'

/-- The admissible transformation on a block depends only on the
original fields on bonds with both endpoints in that block. -/
theorem admissibleTransformation_congr_on_determining_block (S : SeqDom) (t : TransportRule)
    (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ U₀' W W' : Cfg[S]}
    (hUU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hWW : AgreesOnDeterminingBlock S p 0 W W') (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    admissibleTransformation S t U₀ W x = admissibleTransformation S t U₀' W' x := by
  refine admissibleTransformation_congr_of_block_data S t U₀ W U₀' W' p ?_ ?_ x hx
  · exact (admissibleFactorData_congr_on_determining_block S t p hSize hUU hWW p.val.1 le_rfl).2
      _ (determining_centre_mem S p)
  · intro j hj y hy
    exact ⟨transportFromParent_congr_on_determining_block S t p hSize hUU hj y hy,
      transportFromParent_congr_on_determining_block S t p hSize hWW hj y hy⟩

/-- Group-valued transport data and top factors give a group-valued
admissible transformation. -/
theorem admissibleTransformation_mem_of_block_data (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S]) (G : GaugeGroup N)
    (hTop : ∀ (p : BPt S),
      (admissibleFactorData S t U₀ W p.val.1).2 (crd S p.val.1 p.val.2) ∈ G.carrier)
    (hData : ∀ (p : BPt S) j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
      transportFromParent S t U₀ j x ∈ G.carrier ∧ transportFromParent S t W j x ∈ G.carrier)
    (x : Fine[S]) :
    admissibleTransformation S t U₀ W x ∈ G.carrier := by
  classical
  let p := determiningBlockOfFine S x
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  have he : admissibleTransformation S t U₀ W x = admissibleBlockRepresentative S t U₀ W p 0 x := rfl
  rw [he, blockRep_mask S t U₀ W p 0 x hx]
  refine Axial.rep_mem G.carrier (fun _ _ => G.carrier.inv_mem (hTop p)) ?_ ?_ _ _
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · rw [maskBlockTransport, ite_eq_left hz]
      exact (hData p j hz.1 z hz.2).1
    · rw [maskBlockTransport, ite_eq_right hz]
      exact G.carrier.one_mem
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · rw [maskBlockTransport, ite_eq_left hz]
      exact (hData p j hz.1 z hz.2).2
    · rw [maskBlockTransport, ite_eq_right hz]
      exact G.carrier.one_mem

/-- Holomorphy of the assembled representative follows from holomorphy
of the site factors and transports on each determining block. -/
theorem admissibleTransformation_differentiableAt_of_block_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (e₀ : E)
    (S : SeqDom) (t : TransportRule) (U₀ W : E → Cfg[S])
    (hTop : ∀ p : BPt S, DifferentiableAt ℂ (fun e =>
      ((admissibleFactorData S t (U₀ e) (W e) p.val.1).2 (crd S p.val.1 p.val.2) : Mat)) e₀)
    (hData : ∀ (p : BPt S) j, j < p.val.1 → ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
      DifferentiableAt ℂ (fun e => (transportFromParent S t (U₀ e) j x : Mat)) e₀ ∧
      DifferentiableAt ℂ (fun e => (transportFromParent S t (W e) j x : Mat)) e₀)
    (x : Fine[S]) :
    DifferentiableAt ℂ (fun e => (admissibleTransformation S t (U₀ e) (W e) x : Mat)) e₀ := by
  classical
  let p := determiningBlockOfFine S x
  let top (e : E) (j : ℕ) (_ : Level[S,j]) : GLN :=
    ((admissibleFactorData S t (U₀ e) (W e) p.val.1).2 (crd S p.val.1 p.val.2))⁻¹
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  have hF : (fun e => (admissibleTransformation S t (U₀ e) (W e) x : Mat)) =
      fun e => ((Axial.rep p.val.1 (parent S) (top e) (maskBlockTransport S t (U₀ e) p)
        (maskBlockTransport S t (W e) p) 0 x : GLN) : Mat) := by
    funext e
    exact congrArg Units.val (blockRep_mask S t (U₀ e) (W e) p 0 x hx)
  rw [hF]
  refine Axial.rep_differentiableAt _ _ _ _ _ _ (fun _ _ => Axial.units_inv_differentiableAt (hTop p)) ?_ ?_ _ _
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · simpa only [maskBlockTransport, ite_eq_left hz] using (hData p j hz.1 z hz.2).1
    · simp only [maskBlockTransport, ite_eq_right hz]
      exact differentiableAt_const _
  · intro j z
    by_cases hz : j < p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val
    · simpa only [maskBlockTransport, ite_eq_left hz] using (hData p j hz.1 z hz.2).2
    · simp only [maskBlockTransport, ite_eq_right hz]
      exact differentiableAt_const _

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def AnalyticOnDeterminingBlockAt (S : SeqDom) (p : BPt S) (j : ℕ)
    (V : E → Config N (nn (hS S) S.mT S.k j)) (e₀ : E) : Prop :=
  ∀ μ z, levelPoint S j z ∈ S.Δy p.val →
    levelPoint S j (z + unit _ μ) ∈ S.Δy p.val →
    AnalyticAt ℂ (fun e => (V e μ z : Mat)) e₀

/-- Logarithm domains for the one-step averages of bonds in this block. -/
def BlockAveragingChart (S : SeqDom) (p : BPt S) (j : ℕ)
    (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ (y : Level[S,j + 1]), levelPoint S (j + 1) y ∈ S.Δy p.val →
    levelPoint S (j + 1) (y + unit _ μ) ∈ S.Δy p.val →
    LoopsGood V (embedSite[S] j y) μ (hS S)

/-- Mean transports use the open group-mean and path-logarithm charts;
ordered-path transports are products and inverses throughout. -/
def BlockTransportChart (S : SeqDom) (t : TransportRule) (p : BPt S) (j : ℕ)
    (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    match t with
    | .mean => GoodAt V (embedSite[S] j y) (hS S)
    | .axial => True

/-- The open mean chart used for analytic dependence of transports.
The chain covariance estimates may use a smaller domain. -/
def BlockTransportOpenChart (S : SeqDom) (t : TransportRule) (p : BPt S) (j : ℕ)
    (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    match t with
    | .mean =>
      (∀ x i, ‖(quotG V (embedSite[S] j y) (hS S) x i : Mat) - 1‖ < 1) ∧
      ∀ x, ‖expsG V (embedSite[S] j y) (hS S) x‖ < 1 / 512
    | .axial => True

theorem BlockTransportChart.toOpenChart (S : SeqDom) (t : TransportRule) (p : BPt S)
    (j : ℕ) (V : Config N (nn (hS S) S.mT S.k j)) (hChart : BlockTransportChart S t p j V) :
    BlockTransportOpenChart S t p j V := by
  intro y hy
  cases t with
  | axial => trivial
  | mean =>
    have h := hChart y hy
    exact ⟨h.1, fun x => (h.2 x).trans (by norm_num)⟩

/-- Pointwise chart conditions for the averages, transports and logarithms
used by the representative on the chosen determining block. -/
def AdmissibleTransformationAnalyticChart (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S]) (p : BPt S) : Prop :=
  ∀ j < p.val.1,
    let F := (admissibleFactorData S t U₀ W j).1
    BlockAveragingChart S p j (averaged S U₀ j) ∧
    BlockAveragingChart S p j (averaged S W j) ∧
    BlockAveragingChart S p j F ∧
    BlockTransportChart S t p j (averaged S U₀ j) ∧
    BlockTransportChart S t p j (averaged S W j) ∧
    BlockTransportChart S t p j F ∧
    ∀ (y : Level[S,j + 1]), levelPoint S (j + 1) y ∈ S.Δy p.val →
      ∀ x : Pts (hS S),
        ‖((blockTransport t F (embedSite[S] j y) (hS S) x *
          (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ : GLN) : Mat) - 1‖ < 1

theorem one_step_average_analyticAt_on_determining_block
    (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {V : E → Config N (nn (hS S) S.mT S.k j)} {e₀ : E}
    (hV : AnalyticOnDeterminingBlockAt S p j V e₀)
    (hChart : BlockAveragingChart S p j (V e₀)) :
    AnalyticOnDeterminingBlockAt S p (j + 1)
      (fun e => Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j (V e)) e₀ := by
  intro μ y hy hy'
  let z := embedSite[S] j y
  have hMem (x : Level[S,j]) (hx : Bm z (hS S) x ∨ Bp z (hS S) μ x) :
      levelPoint S j x ∈ S.Δy p.val := by
    rcases hx with hx | hx
    · exact bm_mem_determining_block S p hj y hy x hx
    · exact bm_mem_determining_block S p hj (y + unit _ μ) hy' x
        (bp_is_next_bm S (hj.trans_le p.property.1) hSize y μ x hx)
  have he (e : E) : Mcfg (hS S) S.mT S.k (fun _ => True)
      (fun W : GLN => LogM (W : Mat)) j (V e) μ y =
      avgM (SFAnalytic.boxCfg (hS S) (V e) z μ) z μ (hS S) := by
    rw [Mcfg_LogM]
    exact avgM_local hSize (SFAnalytic.boxCfg_eq _ _ _ _)
  simp only [he]
  refine avgM_analyticAt _ (SFAnalytic.boxCfg_analyticAt _ V z μ fun ν x hx =>
    hV ν x (hMem x hx.1) (hMem _ hx.2)) z μ _ ?_
  exact (loopsGood_local hSize (SFAnalytic.boxCfg_eq _ _ _ _)).1 (hChart μ y hy hy')

theorem averaged_analyticAt_on_determining_block
    (S : SeqDom) (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {W : E → Cfg[S]} {e₀ : E} (hW : AnalyticOnDeterminingBlockAt S p 0 W e₀)
    (hChart : ∀ j < p.val.1, BlockAveragingChart S p j (averaged S (W e₀) j)) :
    ∀ j ≤ p.val.1, AnalyticOnDeterminingBlockAt S p j (fun e => averaged S (W e) j) e₀ := by
  intro j
  induction j with
  | zero => exact fun _ => hW
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    exact one_step_average_analyticAt_on_determining_block S p hlt (hSize j hlt) (ih hlt.le) (hChart j hlt)

theorem blockTransport_analyticAt_on_determining_block_of_open_chart
    (S : SeqDom) (t : TransportRule) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {V : E → Config N (nn (hS S) S.mT S.k j)} {e₀ : E}
    (hV : AnalyticOnDeterminingBlockAt S p j V e₀)
    (hChart : BlockTransportOpenChart S t p j (V e₀))
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (x : Pts (hS S)) :
    AnalyticAt ℂ (fun e => (blockTransport t (V e) (embedSite[S] j y) (hS S) x : Mat)) e₀ := by
  classical
  let z := embedSite[S] j y
  let localV (e : E) : Config N (nn (hS S) S.mT S.k j) := fun μ w =>
    if Bm z (hS S) w ∧ Bm z (hS S) (w + unit _ μ) then V e μ w else 1
  have hLocal (e : E) (μ : Fin 4) (w : Level[S,j]) (hw : Bm z (hS S) w)
      (hw' : Bm z (hS S) (w + unit _ μ)) : V e μ w = localV e μ w :=
    (ite_eq_left ⟨hw, hw'⟩).symm
  have hAnalytic (μ : Fin 4) (w : Level[S,j]) :
      AnalyticAt ℂ (fun e => (localV e μ w : Mat)) e₀ := by
    simp only [localV]
    split_ifs with hw
    · exact hV μ w (bm_mem_determining_block S p hj y hy w hw.1)
        (bm_mem_determining_block S p hj y hy _ hw.2)
    · exact analyticAt_const
  have he (e : E) : blockTransport t (V e) z (hS S) x =
      blockTransport t (localV e) z (hS S) x :=
    blockTransport_congr_on_block t hSize (hLocal e) x
  change AnalyticAt ℂ (fun e => (blockTransport t (V e) z (hS S) x : Mat)) e₀
  simp only [he]
  cases t with
  | axial => exact hol_analyticAt localV hAnalytic _
  | mean =>
    have hQ (i : Fin (nG (hS S) x)) : ‖(quotG (localV e₀) z (hS S) x i : Mat) - 1‖ < 1 := by
      simp only [quotG, ← holG_local hSize (hLocal e₀)]
      exact (hChart y hy).1 x i
    have hExps : ‖expsG (localV e₀) z (hS S) x‖ < 1 / 512 := by
      rw [← expsG_local hSize (hLocal e₀)]
      exact (hChart y hy).2 x
    exact trans_analyticAt localV hAnalytic z _ x hQ hExps

theorem blockTransport_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {V : E → Config N (nn (hS S) S.mT S.k j)} {e₀ : E}
    (hV : AnalyticOnDeterminingBlockAt S p j V e₀)
    (hChart : BlockTransportChart S t p j (V e₀))
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    AnalyticAt ℂ (fun e => (blockTransport t (V e) (embedSite[S] j y) (hS S) x : Mat)) e₀ :=
  blockTransport_analyticAt_on_determining_block_of_open_chart S t p hj hSize hV
    (hChart.toOpenChart S t p j (V e₀)) y hy x

private theorem admissibleFactorData_analyticAt_on_determining_block (S : SeqDom) (t : TransportRule)
    (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ W : E → Cfg[S]} {e₀ : E}
    (hU₀ : AnalyticOnDeterminingBlockAt S p 0 U₀ e₀)
    (hW : AnalyticOnDeterminingBlockAt S p 0 W e₀)
    (hChart : AdmissibleTransformationAnalyticChart S t (U₀ e₀) (W e₀) p) :
    let F := fun e => admissibleFactorData S t (U₀ e) (W e)
    ∀ j ≤ p.val.1, AnalyticOnDeterminingBlockAt S p j (fun e => (F e j).1) e₀ ∧
      ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
        AnalyticAt ℂ (fun e => ((F e j).2 y : Mat)) e₀ := by
  intro F j
  induction j with
  | zero => exact fun _ => ⟨hW, fun _ _ => analyticAt_const⟩
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    obtain ⟨hField, hFactor⟩ := ih hlt.le
    obtain ⟨_, _, hMean, hTrans₀, _, hTrans, hLog⟩ := hChart j hlt
    have hBase := averaged_analyticAt_on_determining_block S p hSize hU₀
      (fun l hl => (hChart l hl).1) j hlt.le
    let r (e : E) := admissibleStepFactor S t (U₀ e) j (F e j).1
    have hStep (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
        AnalyticAt ℂ (fun e => (r e y : Mat)) e₀ := by
      let z := embedSite[S] j y
      let T₀ (e : E) (x : Pts (hS S)) := blockTransport t (averaged S (U₀ e) j) z (hS S) x
      let T (e : E) (x : Pts (hS S)) := blockTransport t (F e j).1 z (hS S) x
      have h₀ x := blockTransport_analyticAt_on_determining_block S t p hlt (hSize j hlt) hBase hTrans₀ y hy x
      have h₁ x := blockTransport_analyticAt_on_determining_block S t p hlt (hSize j hlt) hField hTrans y hy x
      have hSum : AnalyticAt ℂ (fun e => ∑ x, LogM ((T e x * (T₀ e x)⁻¹ : GLN) : Mat)) e₀ := by
        refine Finset.analyticAt_fun_sum _ fun x _ => ?_
        have hRatio : AnalyticAt ℂ (fun e => ((T e x * (T₀ e x)⁻¹ : GLN) : Mat)) e₀ := by
          simp only [Units.val_mul]
          exact (h₁ x).fun_mul (inv_analyticAt (h₀ x))
        exact (analyticOnNhd_LogM (N := N) _ (hLog y hy x)).comp_of_eq hRatio rfl
      simp only [r, admissibleStepFactor, expMeanLog, expU_val]
      exact (NormedSpace.exp_analytic _).comp_of_eq
        (hSum.fun_const_smul (c := (((S.L : ℂ) ^ 4)⁻¹))) rfl
    have hAvg := one_step_average_analyticAt_on_determining_block S p hlt (hSize j hlt) hField hMean
    refine ⟨?_, ?_⟩
    · intro μ y hy hy'
      simp only [F, admissibleFactorData, Config.gauge, Units.val_mul]
      exact ((inv_analyticAt (hStep y hy)).fun_mul (hAvg μ y hy hy')).fun_mul (hStep _ hy')
    · intro y hy
      have hy₀ : levelPoint S j (embedSite[S] j y) ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hlt.trans_le p.property.1)]
      simp only [F, admissibleFactorData, Units.val_mul]
      exact (hFactor _ hy₀).fun_mul (hStep y hy)

/-- The actual admissible transformation at a site of a determining block
is jointly analytic in both input configurations on that block's chart. -/
theorem admissibleTransformation_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (U₀ W : E → Cfg[S]) (e₀ : E)
    (hU₀ : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => (U₀ e μ z : Mat)) e₀)
    (hW : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => (W e μ z : Mat)) e₀)
    (hChart : AdmissibleTransformationAnalyticChart S t (U₀ e₀) (W e₀) p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (admissibleTransformation S t (U₀ e) (W e) x : Mat)) e₀ := by
  have hTop := (admissibleFactorData_analyticAt_on_determining_block S t p hSize hU₀ hW hChart
    p.val.1 le_rfl).2 _ (determining_centre_mem S p)
  let P := fun j => ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    AnalyticAt ℂ (fun e => (admissibleBlockRepresentative S t (U₀ e) (W e) p j y : Mat)) e₀
  have hRep : P 0 := by
    refine Nat.decreasingInduction' (motive := P) ?_ (Nat.zero_le p.val.1) ?_
    · intro j hj _ ih y hy
      let z := parent S j y
      let w := parentCoordinate S j y
      have hz := parent_mem_determining_block S p hj y hy
      have hU := averaged_analyticAt_on_determining_block S p hSize hU₀ (fun l hl => (hChart l hl).1) j hj.le
      have hW' := averaged_analyticAt_on_determining_block S p hSize hW (fun l hl => (hChart l hl).2.1) j hj.le
      have hA := blockTransport_analyticAt_on_determining_block S t p hj (hSize j hj) hU
        (hChart j hj).2.2.2.1 z hz w
      have hB := blockTransport_analyticAt_on_determining_block S t p hj (hSize j hj) hW'
        (hChart j hj).2.2.2.2.1 z hz w
      have he e : admissibleBlockRepresentative S t (U₀ e) (W e) p j y =
          (transportFromParent S t (U₀ e) j y)⁻¹ *
          admissibleBlockRepresentative S t (U₀ e) (W e) p (j + 1) z *
          transportFromParent S t (W e) j y := by
        unfold admissibleBlockRepresentative
        rw [Axial.rep_of_lt hj]
      simp only [he, Units.val_mul]
      exact ((inv_analyticAt hA).fun_mul (ih z hz)).fun_mul hB
    · intro y _
      have he e : admissibleBlockRepresentative S t (U₀ e) (W e) p p.val.1 y =
          ((admissibleFactorData S t (U₀ e) (W e) p.val.1).2 (crd S p.val.1 p.val.2))⁻¹ := by
        unfold admissibleBlockRepresentative
        rw [Axial.rep_of_ge (le_refl p.val.1)]
      simp only [he]
      exact inv_analyticAt hTop
  have hx' : levelPoint S 0 x ∈ S.Δy p.val := hx
  have he (e : E) : admissibleTransformation S t (U₀ e) (W e) x =
      admissibleBlockRepresentative S t (U₀ e) (W e) p 0 x :=
    admissibleTransformation_on_block S t (U₀ e) (W e) p (Nat.zero_le _) x hx'
  simpa only [he] using hRep x hx'

/-- Joint holomorphy for the physical move \(W=e^{ia_0 A}U_0\). -/
theorem admissibleTransformation_move_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (U₀ : E → Cfg[S]) (A : E → Forms[S]) (e₀ : E)
    (hU₀ : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => (U₀ e μ z : Mat)) e₀)
    (hA : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => A e μ z) e₀)
    (hChart : AdmissibleTransformationAnalyticChart S t (U₀ e₀)
      (AverageHolo.moveC (U₀ e₀) (aC S • A e₀)) p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (admissibleTransformation S t (U₀ e)
      (AverageHolo.moveC (U₀ e) (aC S • A e)) x : Mat)) e₀ := by
  refine admissibleTransformation_analyticAt_on_determining_block S t p hSize U₀
    (fun e => AverageHolo.moveC (U₀ e) (aC S • A e)) e₀ hU₀ ?_ hChart x hx
  intro μ z hz hz'
  simp only [AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply]
  exact ((NormedSpace.exp_analytic _).comp_of_eq
    (((hA μ z hz hz').fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)) rfl).fun_mul
      (hU₀ μ z hz hz')

end Analytic

/-- The transformation in a Landau representation is the canonical
admissible transformation of its ungauged field. -/
theorem admissibleTransformation_eq_of_landau_representation (S : SeqDom) (t : TransportRule)
    (U₀ U : Cfg[S]) (A : Forms[S]) (u : Fine[S] → GLN)
    (hMove : U = (AverageHolo.moveC U₀ (aC S • A)).gauge u)
    (hAxial : InAxialGauge S t U₀ U) (hAdmissible : Admissible S t U₀ u)
    (hDomain : AdmissibleTransformationDomain S t U₀ (AverageHolo.moveC U₀ (aC S • A)) u) :
    u = admissibleTransformation S t U₀ (AverageHolo.moveC U₀ (aC S • A)) := by
  exact admissibleTransformation_unique _ _ _ _ _ ⟨hMove ▸ hAxial, hAdmissible, hDomain⟩

end

end CoreLean.RetainedGauge
