module

public import CoreLean.WalkAgree

@[expose] public section

/-! # Configurations agreeing on boxes, and the holonomies of their paths

Two configurations on tori of possibly different sizes *agree on the boxes of the radius `R` around `y` and `y'`*
(`AgreeOn`) if they take the same value at the bonds `(y + v, μ)` and `(y' + v, μ)` for every integer vector `v` with
`|v_i| ≤ R`. Then the holonomies of the segments and staircase paths starting at matching offsets agree
(`hol_seg_agree`, `hol_segZ_agree`, `hol_stair_agree`), and so do the averages built from them (`avgZ_agree`,
`avgG_agree`). This is the form in which the locality of the multiscale averages is carried from one torus to
another. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Configurations agreeing on boxes**: `V'_μ(y' + v) = V_μ(y + v)` for `|v_i| ≤ R`. -/
def AgreeOn {n n' : ℕ} (V : Config N n) (V' : Config N n') (y : Site n) (y' : Site n') (R : ℕ) : Prop :=
  ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, V' μ (ofs y' v) = V μ (ofs y v)

lemma ofs_ofs {n : ℕ} (y : Site n) (w v : Fin 4 → ℤ) : ofs (ofs y w) v = ofs y (w + v) := by
  unfold ofs
  funext σ
  simp only [Pi.add_apply]
  push_cast
  ring

lemma ofs_zero {n : ℕ} (y : Site n) : ofs y 0 = y := by
  unfold ofs
  funext σ
  simp

/-- The agreement on smaller boxes around shifted points. -/
lemma AgreeOn.shift {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) (w : Fin 4 → ℤ) (R' : ℕ) (hw : ∀ i, |w i| + R' ≤ R) :
    AgreeOn V V' (ofs y w) (ofs y' w) R' := by
  intro v hv μ
  rw [ofs_ofs, ofs_ofs]
  refine h (w + v) (fun i => ?_) μ
  have := hw i
  have := hv i
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by omega)

lemma AgreeOn.mono {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) {R' : ℕ} (hR : R' ≤ R) : AgreeOn V V' y y' R' :=
  fun v hv μ => h v (fun i => (hv i).trans (by exact_mod_cast hR)) μ

/-- The value on a bond at a matching offset. -/
lemma val_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'}
    {R : ℕ} (h : AgreeOn V V' y y' R) (o : Fin 4 → ℤ) (ho : ∀ i, |o i| + 1 ≤ R) (ρ : Fin 4) (s : Bool) :
    V'.val ⟨ofs y' o, ρ, s⟩ = V.val ⟨ofs y o, ρ, s⟩ := by
  cases s
  · -- the negative bond: the value on the bond ending at the site
    have e : ∀ {m : ℕ} [NeZero m] (z : Site m), ofs z o - unit m ρ = ofs z (o + Pi.single ρ (-1)) := by
      intro m _ z
      rw [ofs_add_single]
      simp [sub_eq_add_neg]
    simp only [Config.val, Bool.false_eq_true, ite_false]
    rw [e, e, h _ (fun i => ?_) ρ]
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := ho i
    by_cases hi : i = ρ
    · subst hi; simp; omega
    · simp [hi]; omega
  · simp only [Config.val, ite_true]
    exact h o (fun i => by have := ho i; omega) ρ

lemma ofs_add_dvec {n : ℕ} [NeZero n] (z : Site n) (o : Fin 4 → ℤ) (ρ : Fin 4) (s : Bool) :
    ofs z o + dvec ρ s = ofs z (o + Pi.single ρ (if s then 1 else -1)) := by
  rw [ofs_add_single]
  cases s <;> simp [dvec]

/-- **The holonomies of matching segments agree.** -/
lemma hol_seg_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (ρ : Fin 4) (s : Bool) :
    ∀ (k : ℕ) (o : Fin 4 → ℤ), (∀ i, |o i| + k + 1 ≤ R) →
      V'.hol (seg ρ s (ofs y' o) k) = V.hol (seg ρ s (ofs y o) k)
  | 0, _, _ => rfl
  | k + 1, o, ho => by
    simp only [seg]
    rw [hol_cons, hol_cons, val_agree h o (fun i => by have := ho i; omega), ofs_add_dvec, ofs_add_dvec,
      hol_seg_agree h ρ s k _ (fun i => ?_)]
    have hc : |(Pi.single ρ (if s then (1 : ℤ) else -1) : Fin 4 → ℤ) i| ≤ 1 := by
      by_cases hi : i = ρ
      · subst hi; cases s <;> simp
      · simp [hi]
    have := ho i
    have h2 := abs_add_le (o i) ((Pi.single ρ (if s then (1 : ℤ) else -1) : Fin 4 → ℤ) i)
    rw [Pi.add_apply]
    push_cast at this ⊢
    omega

/-- **The holonomies of matching signed segments agree.** -/
lemma hol_segZ_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (ρ : Fin 4) (o : Fin 4 → ℤ) (k : ℤ)
    (ho : ∀ i, |o i| + |k| + 1 ≤ R) : V'.hol (segZ ρ (ofs y' o) k) = V.hol (segZ ρ (ofs y o) k) := by
  rw [segZ_eq, segZ_eq]
  exact hol_seg_agree h ρ _ k.natAbs o (fun i => by have := ho i; rw [Int.natCast_natAbs]; omega)

/-- **The holonomies of matching staircases agree.** -/
lemma hol_stair_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (m : Fin 4 → ℤ) :
    ∀ (l : List (Fin 4)) (o : Fin 4 → ℤ), (∀ i, |o i| + (l.map fun μ => |m μ|).sum + 1 ≤ R) →
      V'.hol (stair y' m l o) = V.hol (stair y m l o)
  | [], _, _ => rfl
  | μ :: l, o, ho => by
    simp only [stair]
    rw [hol_append, hol_append, hol_segZ_agree h μ o (m μ) (fun i => by
        have := ho i
        have hs : 0 ≤ (l.map fun μ => |m μ|).sum := List.sum_nonneg (by simp)
        simp only [List.map_cons, List.sum_cons] at this
        omega),
      hol_stair_agree h m l _ (fun i => ?_)]
    have := ho i
    simp only [List.map_cons, List.sum_cons] at this
    have hc : |(Pi.single μ (m μ) : Fin 4 → ℤ) i| ≤ |m μ| := by
      by_cases hi : i = μ
      · subst hi; simp
      · simp [hi]
    have h2 := abs_add_le (o i) ((Pi.single μ (m μ) : Fin 4 → ℤ) i)
    rw [Pi.add_apply]
    omega

section Averages

open AverageHolo BlockPaths

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The canonical averages of configurations agreeing on boxes agree.** -/
lemma avgZ_agree {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ x, Fintype (P x)] {n n' : ℕ} [NeZero n] [NeZero n']
    {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R)
    (inN : GLN → Prop) (log : GLN → Mat) (κ : Fin 4) (L : ℤ) (off : ι → Fin 4 → ℤ) (ord : ∀ x, P x → List (Fin 4))
    (hL : |L| + 1 ≤ R) (h1 : ∀ x Γ, ((ord x Γ).map fun μ => |off x μ|).sum + |L| + 1 ≤ R)
    (h2 : ∀ x i, |off x i| + |L| + 1 ≤ R) :
    avgZ inN log V' y' κ L off ord = avgZ inN log V y κ L off ord := by
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| = 0 := fun i => by simp
  have e1 : (fun x Γ => V'.hol (stair y' (off x) (ord x Γ) 0)) =
      (fun x Γ => V.hol (stair y (off x) (ord x Γ) 0)) := by
    funext x Γ
    exact hol_stair_agree h (off x) (ord x Γ) 0 (fun i => by
      have := h1 x Γ; have := h0 i; have := abs_nonneg L; omega)
  have e2 : (fun x => V'.hol (segZ κ (ofs y' (off x)) L)) = (fun x => V.hol (segZ κ (ofs y (off x)) L)) := by
    funext x
    exact hol_segZ_agree h κ (off x) L (h2 x)
  have hsh : AgreeOn V V' (ofs y (Pi.single κ L)) (ofs y' (Pi.single κ L)) (R - L.natAbs) := by
    refine h.shift _ _ fun i => ?_
    have hc : |(Pi.single κ L : Fin 4 → ℤ) i| ≤ |L| := by
      by_cases hi : i = κ
      · subst hi; simp
      · simp [hi]
    have hn : ((L.natAbs : ℕ) : ℤ) = |L| := Int.natCast_natAbs L
    have hle : L.natAbs ≤ R := by omega
    push_cast [hle]
    omega
  have e3 : (fun x Γ' => V'.hol (stair (ofs y' (Pi.single κ L)) (off x) (ord x Γ') 0)) =
      (fun x Γ' => V.hol (stair (ofs y (Pi.single κ L)) (off x) (ord x Γ') 0)) := by
    funext x Γ
    refine hol_stair_agree hsh (off x) (ord x Γ) 0 (fun i => ?_)
    have := h1 x Γ
    have := h0 i
    have hn : ((L.natAbs : ℕ) : ℤ) = |L| := Int.natCast_natAbs L
    have hle : L.natAbs ≤ R := by omega
    push_cast [hle]
    omega
  have e4 : V'.hol (segZ κ y' L) = V.hol (segZ κ y L) := by
    have := hol_segZ_agree h κ 0 L (fun i => by have := h0 i; omega)
    rwa [ofs_zero, ofs_zero] at this
  unfold avgZ
  rw [e1, e2, e3, e4]

/-- The offsets of the points of a block have the size at most `h`. -/
lemma abs_offP_le (h : ℕ) (x : Pts h) (i : Fin 4) : |offP h x i| ≤ (h : ℤ) := by
  have := (x i).isLt
  simp only [offP]
  rw [abs_le]
  constructor <;> omega

/-- **The averages `M(𝐔)` of configurations agreeing on boxes of the radius `5h + |L| + 1` agree.** -/
lemma avgG_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (inN : GLN → Prop) (log : GLN → Mat) (κ : Fin 4) (hh : ℕ)
    (L : ℤ) (hR : 5 * (hh : ℤ) + |L| + 1 ≤ R) :
    avgG inN log V' y' κ hh L = avgG inN log V y κ hh L := by
  unfold avgG
  refine avgZ_agree h inN log κ L (offP hh) (ordG hh) (by have : (0 : ℤ) ≤ hh := (by positivity); omega)
    (fun x Γ => ?_) (fun x i => by have := abs_offP_le hh x i; omega)
  have hlen : (ordG hh x Γ).length = 4 := (ordG_perm hh x Γ).length_eq
  have hs : ((ordG hh x Γ).map fun μ => |offP hh x μ|).sum ≤
      ((ordG hh x Γ).map fun μ => |offP hh x μ|).length • (hh : ℤ) := by
    refine List.sum_le_length_nsmul _ _ fun a ha => ?_
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 ha
    exact abs_offP_le hh x μ
  rw [List.length_map, hlen] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs
  omega

end Averages

section Levels

open MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (hh : ℕ) {m k m' k' : ℕ}

/-- **The relative averages of configurations agreeing on boxes agree on the coarse boxes**: the radius `R'` on the
coarse lattice needs `LR' + 5h + L + 1` on the fine one. -/
lemma Mcfg_agree (inN : GLN → Prop) (log : GLN → Mat) {j : ℕ} (hj : j < k) (hj' : j < k')
    {V : Config N (nn hh m k j)} {V' : Config N (nn hh m' k' j)} {y : Site (nn hh m k (j + 1))}
    {y' : Site (nn hh m' k' (j + 1))} {R R' : ℕ} (hA : AgreeOn V V' (up hh m k j y) (up hh m' k' j y') R)
    (hR : (2 * hh + 1) * R' + 5 * hh + (2 * hh + 1) + 1 ≤ R) :
    AgreeOn (Mcfg hh m k inN log j V) (Mcfg hh m' k' inN log j V') y y' R' := by
  intro v hv κ
  show AverageHolo.avgG inN log V' (up hh m' k' j (ofs y' v)) κ hh (2 * hh + 1) =
    AverageHolo.avgG inN log V (up hh m k j (ofs y v)) κ hh (2 * hh + 1)
  rw [up_ofs hh m' k' j hj', up_ofs hh m k j hj]
  refine avgG_agree (R := 5 * hh + (2 * hh + 1) + 1) (hA.shift _ _ fun i => ?_) inN log κ hh _ ?_
  · have := hv i
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    rw [abs_mul, abs_of_nonneg hL]
    have : Lz hh * |v i| ≤ Lz hh * (R' : ℤ) := mul_le_mul_of_nonneg_left this hL
    unfold Lz at this ⊢
    push_cast at hR ⊢
    nlinarith
  · push_cast
    rw [abs_of_nonneg (by positivity)]

/-- The site of the fine lattice below a site of the level `l`. -/
def upN (m k : ℕ) : ∀ l, Site (nn hh m k l) → Site (nn hh m k 0)
  | 0, y => y
  | l + 1, y => upN m k l (up hh m k l y)

/-- The radius on the fine lattice which carries the radius `R` on the level `l`. -/
def radL : ℕ → ℕ → ℕ
  | 0, R => R
  | l + 1, R => radL l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1)

/-- **The multiscale averages of configurations agreeing on fine boxes agree on the boxes of the levels.** -/
lemma Mpow_agree (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeOn U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      AgreeOn (Mpow hh m k inN log U l) (Mpow hh m' k' inN log U' l) y y' R
  | 0, _, _, _, _, _, hA => hA
  | l + 1, hl, hl', y, y', R, hA =>
    Mcfg_agree hh inN log (by omega) (by omega)
      (Mpow_agree inN log U U' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') _ hA) le_rfl

end Levels

section Transports

open MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice BlockPaths

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The staircases of the points of a block have the length at most `4h`. -/
lemma ordG_sum_le (hh : ℕ) (x : Pts hh) (Γ : Ords (offP hh x)) :
    ((ordG hh x Γ).map fun μ => |offP hh x μ|).sum ≤ 4 * (hh : ℤ) := by
  have hlen : (ordG hh x Γ).length = 4 := (ordG_perm hh x Γ).length_eq
  have hs : ((ordG hh x Γ).map fun μ => |offP hh x μ|).sum ≤
      ((ordG hh x Γ).map fun μ => |offP hh x μ|).length • (hh : ℤ) := by
    refine List.sum_le_length_nsmul _ _ fun a ha => ?_
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 ha
    exact abs_offP_le hh x μ
  rw [List.length_map, hlen, nsmul_eq_mul] at hs
  push_cast at hs
  exact hs

/-- **The transports `𝐔(y, x)` of configurations agreeing on the boxes of the radius `4h + 1` agree.** -/
lemma trans_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (hA : AgreeOn V V' y y' R) (hh : ℕ) (hR : 4 * hh + 1 ≤ R) (x : Pts hh) :
    RelativeAverage.trans V' y' hh x = RelativeAverage.trans V y hh x := by
  have hG : ∀ Γ, holG V' y' hh x Γ = holG V y hh x Γ := fun Γ =>
    hol_stair_agree hA (offP hh x) (ordG hh x Γ) 0 (fun i => by
      have := ordG_sum_le hh x Γ
      simp only [Pi.zero_apply, abs_zero, zero_add]
      omega)
  unfold RelativeAverage.trans expsG
  simp only [hG]

/-- **The products of transports along the levels agree** when the transports of every level agree at the sites
which the recursion visits (`|y| + L^l ≤ B`). -/
lemma WB_congr (hh : ℕ) {nn nn' : ℕ → ℕ} [∀ l, NeZero (nn l)] [∀ l, NeZero (nn' l)] (base : ∀ l, Site (nn l))
    (base' : ∀ l, Site (nn' l)) (V : ∀ l, Config N (nn l)) (V' : ∀ l, Config N (nn' l)) (B : ℤ) :
    ∀ (l : ℕ) (y : Fin 4 → ℤ) (p : Fin l → Pts hh), (∀ i, |y i| + Lz hh ^ l ≤ B) →
      (∀ l' < l, ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ B) → ∀ x,
        RelativeAverage.trans (V' l') (img hh (base' l') l' z) hh x =
          RelativeAverage.trans (V l') (img hh (base l') l' z) hh x) →
      WB hh nn' base' V' l y p = WB hh nn base V l y p
  | 0, _, _, _, _ => rfl
  | l + 1, y, p, hy, hT => by
    have hL : (0 : ℤ) < Lz hh := Lz_pos hh
    have hLl : (0 : ℤ) < Lz hh ^ l := pow_pos hL l
    simp only [WB]
    rw [hT l (Nat.lt_succ_self l) y (fun i => by
        have := hy i; have : (0 : ℤ) ≤ Lz hh ^ (l + 1) := by positivity
        linarith) (p 0),
      WB_congr hh base base' V V' B l _ (Fin.tail p) (fun i => ?_) (fun l' hl' => hT l' (by omega))]
    have hyi := hy i
    have ho := abs_offP_le hh (p 0) i
    have hb : |(y + Lz hh ^ l • offP hh (p 0)) i| ≤ |y i| + Lz hh ^ l * hh := by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hLl]
      have := mul_le_mul_of_nonneg_left ho hLl.le
      linarith
    have hpow : Lz hh ^ (l + 1) = Lz hh ^ l * (2 * hh + 1) := by rw [pow_succ]; rfl
    rw [hpow] at hyi
    nlinarith

/-- `Lⁱ` of the base point of the level `l` is the base point of the fine lattice. -/
lemma upN_baseOf (hh m k : ℕ) (c : Fin 4 → ℤ) (j : ℕ) (hj : j ≤ k) :
    ∀ l, l ≤ j → upN hh m k l (baseOf hh m k c j l) = baseOf hh m k c j 0
  | 0, _ => rfl
  | l + 1, hl => by
    simp only [upN]
    rw [base_up hh m k c j l (by omega) (by omega)]
    exact upN_baseOf hh m k c j hj l (by omega)

/-- `|z / b| ≤ Q` for `|z| ≤ bQ`, `b > 0`. -/
lemma abs_ediv_le {z b Q : ℤ} (hb : 0 < b) (hz : |z| ≤ b * Q) : |z / b| ≤ Q := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  rw [abs_le]
  constructor
  · exact Int.le_ediv_of_mul_le hb (by linarith)
  · exact Int.ediv_le_of_le_mul hb (by linarith)

/-- The radius on the fine lattice which carries the transports `W(y, ·)` from a point of the level `j`. -/
def radW (hh j : ℕ) : ℕ := (Finset.range j).sup fun l => radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)

/-- **The transports from a point of the level `j` agree** for configurations agreeing on the fine boxes of the
radius `radW h j` around the point. -/
lemma WB_Mpow_agree (hh m k m' k' : ℕ) (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) (c c' : Fin 4 → ℤ) (j : ℕ) (hj : j ≤ k) (hj' : j ≤ k') (p p' : Fin j → Pts hh)
    (hp : p' = p) {y : Site (nn hh m k 0)} {y' : Site (nn hh m' k' 0)} (hy : baseOf hh m k c j 0 = y)
    (hy' : baseOf hh m' k' c' j 0 = y') (hA : AgreeOn U U' y y' (radW hh j)) :
    WB hh (nn hh m' k') (baseOf hh m' k' c' j) (fun l => Mpow hh m' k' inN log U' l) j 0 p' =
      WB hh (nn hh m k) (baseOf hh m k c j) (fun l => Mpow hh m k inN log U l) j 0 p := by
  subst hp
  have hL : (0 : ℤ) < Lz hh := Lz_pos hh
  refine WB_congr hh _ _ _ _ (Lz hh ^ j) j 0 _ (fun i => by simp) (fun l hl z hz x => ?_)
  -- the agreement at the level `l`
  have hrad : radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1) ≤ radW hh j :=
    Finset.le_sup (f := fun l => radL hh l ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)) (Finset.mem_range.2 hl)
  have hAl := Mpow_agree hh inN log U U' l (by omega) (by omega) (baseOf hh m k c j l) (baseOf hh m' k' c' j l)
    ((2 * hh + 1) ^ (j - l) + 4 * hh + 1)
    (by rw [upN_baseOf hh m k c j hj l hl.le, upN_baseOf hh m' k' c' j hj' l hl.le, hy, hy']; exact hA.mono hrad)
  unfold img
  refine trans_agree (hAl.shift (qt hh l z) (4 * hh + 1) fun i => ?_) hh le_rfl x
  -- the coarse offset of `z` is at most `L^{j-l}`
  have hq : |qt hh l z i| ≤ Lz hh ^ (j - l) := by
    refine abs_ediv_le (pow_pos hL l) ?_
    rw [← pow_add, show l + (j - l) = j by omega]
    exact hz i
  have e : (((2 * hh + 1) ^ (j - l) + 4 * hh + 1 : ℕ) : ℤ) = Lz hh ^ (j - l) + (4 * hh + 1 : ℕ) := by
    unfold Lz; push_cast; ring
  rw [e]
  omega

/-- **The transports `W(y, x)` of the averages of two sequences with the same `L` agree** at points of the same
level `j` and sites `x, x'` with the same offsets, for configurations agreeing on the boxes of the radius `radW h j`. -/
theorem Wlev_agree (S S' : Lattices.SeqDom) (hL : S'.L = S.L) (U : Config N (SequenceAverages.N0 S))
    (U' : Config N (SequenceAverages.N0 S')) (j : ℕ) (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    {y x : Site (SequenceAverages.N0 S)} {y' x' : Site (SequenceAverages.N0 S')}
    (hlat : Blocks.InLat S.L j y) (hlat' : Blocks.InLat S'.L j y')
    (hx : ∀ ν, (x' ν - y' ν).valMinAbs = (x ν - y ν).valMinAbs)
    (hA : AgreeOn U U' y y' (radW (SequenceAverages.hS S) j)) :
    SFBounds.Wlev S' U' j y' hlat' x' = SFBounds.Wlev S U j y hlat x := by
  rcases S' with ⟨L', hodd', h3', k', mT', h1', mM', hmM', R', hR1', Ω', hΩ0', hΩs', hΩt', hcub', hsep'⟩
  dsimp only at hL
  subst hL
  unfold SFBounds.Wlev
  exact WB_Mpow_agree (SequenceAverages.hS S) S.mT S.k mT' k' _ _ U U' _ _ j hj hj' _ _
    (by
      congr 1
      funext σ
      apply Fin.ext
      simp only [SmallFieldBlocks.psi, hx σ]
      rfl)
    (SFBounds.baseOf_zero S hlat) (SFBounds.baseOf_zero _ hlat') hA

/-- **The transports `W_𝐔(y, x)` of the fine models of two sequences with the same `L` agree** at points of the same
scale with sites of the same offsets, for configurations agreeing on the boxes of the radius `radW h j(y)`. -/
theorem Wf_agree (S S' : Lattices.SeqDom) (hL : S'.L = S.L) (U : Config N (SequenceAverages.N0 S))
    (U' : Config N (SequenceAverages.N0 S')) {y x : Site (SequenceAverages.N0 S)}
    {y' x' : Site (SequenceAverages.N0 S')} (hsc : S'.toDomSeq.sc y' = S.toDomSeq.sc y)
    (hj : S.toDomSeq.sc y ≤ S.k) (hj' : S.toDomSeq.sc y ≤ S'.k)
    (hlat : Blocks.InLat S.L (S.toDomSeq.sc y) y) (hlat' : Blocks.InLat S'.L (S'.toDomSeq.sc y') y')
    (hx : ∀ ν, (x' ν - y' ν).valMinAbs = (x ν - y ν).valMinAbs)
    (hA : AgreeOn U U' y y' (radW (SequenceAverages.hS S) (S.toDomSeq.sc y))) :
    SFBounds.Wf S' U' y' x' = SFBounds.Wf S U y x := by
  unfold SFBounds.Wf
  rw [dite_eq_left_of_eq_true (eq_true hlat), dite_eq_left_of_eq_true (eq_true hlat')]
  have key : ∀ j' (e : j' = S.toDomSeq.sc y) (hl : Blocks.InLat S'.L j' y'),
      SFBounds.Wlev S' U' j' y' hl x' = SFBounds.Wlev S U (S.toDomSeq.sc y) y hlat x := by
    intro j' e hl
    subst e
    exact Wlev_agree S S' hL U U' _ hj hj' hlat hl hx hA
  exact key _ hsc hlat'

end Transports

end GridMaps
end CoreLean
