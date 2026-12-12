import Target

open MvPolynomial Matrix

abbrev BVec := Fin 2 → ℂ
abbrev BMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev BPair := Fin 2 → BMat
abbrev BWord (n : ℕ) := Fin n → Fin 2
abbrev BTens (n : ℕ) := BWord n → ℂ

def BPoly {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial ι ℂ, ∀ x, eval x p = f x

variable {ι τ : Type} {f g : (ι → ℂ) → ℂ}

theorem bp_var (i : ι) : BPoly (fun x => x i) :=
  ⟨X i, fun _ => eval_X _⟩

theorem bp_const (c : ℂ) : BPoly (ι := ι) (fun _ => c) :=
  ⟨C c, fun _ => eval_C _⟩

theorem BPoly.add (hf : BPoly f) (hg : BPoly g) : BPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p + q, fun x => by rw [map_add, hp, hq]⟩

theorem BPoly.neg (hf : BPoly f) : BPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p, fun x => by rw [map_neg, hp]⟩

theorem BPoly.mul (hf : BPoly f) (hg : BPoly g) : BPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p * q, fun x => by rw [map_mul, hp, hq]⟩

theorem BPoly.pow (hf : BPoly f) (n : ℕ) : BPoly (fun x => f x ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p ^ n, fun x => by rw [map_pow, hp]⟩

theorem bp_sum {κ : Type} [Fintype κ] {h : (ι → ℂ) → κ → ℂ}
    (hh : ∀ i, BPoly (fun x => h x i)) : BPoly (fun x => ∑ i, h x i) := by
  choose p hp using hh
  exact ⟨∑ i, p i, fun x => by simp only [map_sum, hp]⟩

theorem bp_bind (p : τ → MvPolynomial ι ℂ) (q : MvPolynomial τ ℂ) (x : ι → ℂ) :
    eval x (bind₁ p q) = eval (fun i => eval x (p i)) q :=
  aeval_bind₁ x p q

theorem bp_comp {F : (ι → ℂ) → τ → ℂ} {h : (τ → ℂ) → ℂ}
    (hF : ∀ i, BPoly (fun x => F x i)) (hh : BPoly h) :
    BPoly (fun x => h (F x)) := by
  choose p hp using hF
  obtain ⟨q,hq⟩ := hh
  exact ⟨bind₁ p q, fun x => by rw [bp_bind]; simp only [hp, hq]⟩

theorem b_param_mem {n : ℕ} {x : BTens n} (hx : x ∈ OBparam n) : x ∈ XN n :=
  zeroLocus_vanishingIdeal_le (OBparam n) hx

theorem b_extend {n : ℕ} {F G D : BTens n → ℂ}
    (hF : BPoly F) (hG : BPoly G) (hD : BPoly D)
    (h : ∀ x ∈ OBparam n, D x ≠ 0 → F x = G x) :
    ∀ x ∈ XN n, D x ≠ 0 → F x = G x := by
  obtain ⟨p,hp⟩ := hD.mul (hF.add hG.neg)
  intro x hx hd
  have he : eval x p = 0 := by
    apply hx p
    intro y hy
    change eval y p = 0
    simp only [hp]
    by_cases hz : D y = 0
    · rw [hz, zero_mul]
    · rw [h y hy hz, add_neg_cancel, mul_zero]
  simp only [hp, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)

variable {d : ℕ}
abbrev BSq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def BPM (M : (ι → ℂ) → BSq d) : Prop := ∀ i j, BPoly (fun x => M x i j)

variable {M U : (ι → ℂ) → BSq d}

theorem BPM.lift (hM : BPM M) :
    ∃ P : Matrix (Fin d) (Fin d) (MvPolynomial ι ℂ), ∀ x, (eval x).mapMatrix P = M x := by
  unfold BPM BPoly at hM
  choose P hP using hM
  refine ⟨Matrix.of P, fun x => ?_⟩
  ext i j
  exact hP i j x

theorem BPM.det (hM : BPM M) : BPoly (fun x => (M x).det) := by
  obtain ⟨P,hP⟩ := hM.lift
  exact ⟨P.det, fun x => by rw [RingHom.map_det, hP]⟩

theorem BPM.adj (hM : BPM M) : BPM (fun x => (M x).adjugate) := by
  obtain ⟨P,hP⟩ := hM.lift
  intro i j
  refine ⟨P.adjugate i j, fun x => ?_⟩
  change (eval x).mapMatrix P.adjugate i j = _
  rw [RingHom.map_adjugate, hP]

theorem BPM.mul (hM : BPM M) (hU : BPM U) : BPM (fun x => M x * U x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact bp_sum (fun k => (hM i k).mul (hU k j))

theorem BPM.pow (hM : BPM M) (n : ℕ) : BPM (fun x => M x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun i j => bp_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hM

theorem BPM.mv (hM : BPM M) {v : (ι → ℂ) → Fin d → ℂ}
    (hv : ∀ i, BPoly (fun x => v x i)) (i) : BPoly (fun x => (M x *ᵥ v x) i) :=
  bp_sum (fun k => (hM i k).mul (hv k))

noncomputable def bProd {n : ℕ} (A : BPair) (w : BWord n) : BMat :=
  (List.ofFn fun i => A (w i)).prod

theorem bProd_succ {n : ℕ} (A : BPair) (w : BWord (n+1)) :
    bProd A w = A (w 0) * bProd A (fun i => w i.succ) := by
  simp [bProd, List.ofFn_succ]

theorem bp_prod {A : (ι → ℂ) → BPair} (hA : ∀ i, BPM (fun x => A x i))
    {n : ℕ} (w : BWord n) : BPM (fun x => bProd (A x) w) := by
  induction n with
  | zero => simp [bProd]; exact fun i j => bp_const _
  | succ n ih =>
    simp only [bProd_succ]
    exact (hA _).mul (ih _)

theorem bp_dot {u v : (ι → ℂ) → BVec} (hu : ∀ i, BPoly (fun x => u x i))
    (hv : ∀ i, BPoly (fun x => v x i)) : BPoly (fun x => u x ⬝ᵥ v x) :=
  bp_sum (fun k => (hu k).mul (hv k))

abbrev BIdx := (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Fin 2)

noncomputable def bModel (n : ℕ) (x : BIdx → ℂ) : BTens n :=
  mpsAmp n (fun i => Matrix.of fun j k => x (.inl (i,j,k)))
    (fun j => x (.inr (.inl j))) (fun k => x (.inr (.inr k)))

theorem bp_model {n : ℕ} (w : BWord n) : BPoly (fun x => bModel n x w) := by
  let A : (BIdx → ℂ) → BPair := fun x i => Matrix.of fun j k => x (.inl (i,j,k))
  let u : (BIdx → ℂ) → BVec := fun x j => x (.inr (.inl j))
  let v : (BIdx → ℂ) → BVec := fun x k => x (.inr (.inr k))
  have hA : ∀ i, BPM (fun x => A x i) := fun i j k => bp_var _
  exact bp_dot (u := u) (v := fun x => bProd (A x) w *ᵥ v x) (fun _ => bp_var _)
    ((bp_prod hA w).mv (v := v) (fun _ => bp_var _))

theorem b_prime (n : ℕ) :
    (vanishingIdeal ℂ (XN n) : Ideal (MvPolynomial (BWord n) ℂ)).IsPrime := by
  choose p hp using (bp_model (n := n))
  have he (q : MvPolynomial (BWord n) ℂ) (x : BIdx → ℂ) :
      eval x (bind₁ p q) = eval (bModel n x) q := by
    rw [bp_bind]
    simp only [hp]
  have hi : vanishingIdeal ℂ (XN n) = RingHom.ker (bind₁ p).toRingHom := by
    ext q
    change q ∈ vanishingIdeal ℂ (XN n) ↔ bind₁ p q = 0
    constructor
    · intro h
      apply MvPolynomial.funext
      intro x
      rw [he, map_zero]
      exact h _ (b_param_mem ⟨_, _, _, rfl⟩)
    · intro h y hy
      apply hy q
      rintro _ ⟨A,u,v,rfl⟩
      let x : BIdx → ℂ := Sum.elim (fun s => A s.1 s.2.1 s.2.2) (Sum.elim u v)
      change eval (bModel n x) q = 0
      rw [← he, h, map_zero]
  rw [hi]
  exact RingHom.ker_isPrime _

-- Split off the first physical index, keeping matrix multiplication in word order.
noncomputable def bS (A : BPair) : BMat := A 0 + A 1

noncomputable def bSum (n a : ℕ) {m : ℕ} (A : BPair) (u : BWord m) : BMat :=
  ∑ w : BWord n, if ∀ i j, (i : Fin n).val = a + (j : Fin m).val → w i = u j
    then bProd A w else 0

theorem b_split {n : ℕ} (F : BWord (n+1) → BMat) :
    ∑ w, F w = ∑ i : Fin 2, ∑ v : BWord n, F (Fin.cons i v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem b_drop {n m : ℕ} (a : ℕ) (i : Fin 2) (v : BWord n) (u : BWord m) :
    (∀ k j, (k : Fin (n+1)).val = a+1 + (j : Fin m).val → (Fin.cons i v : BWord (n+1)) k = u j) ↔
    (∀ k j, (k : Fin n).val = a + (j : Fin m).val → v k = u j) := by
  constructor
  · intro h k j e
    simpa using h k.succ j (by simp; omega)
  · intro h k j e
    cases k using Fin.cases with
    | zero => simp at e; omega
    | succ k => simpa using h k j (by simp at e; omega)

theorem b_keep {n m : ℕ} (i : Fin 2) (v : BWord n) (u : BWord (m+1)) :
    (∀ k j, (k : Fin (n+1)).val = 0 + (j : Fin (m+1)).val → (Fin.cons i v : BWord (n+1)) k = u j) ↔
    i = u 0 ∧ (∀ k j, (k : Fin n).val = 0 + (j : Fin m).val → v k = u j.succ) := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 0 rfl, fun k j e => by
      simpa using h k.succ j.succ (by simpa using e)⟩
  · rintro ⟨rfl,h⟩ k j e
    cases k using Fin.cases <;> cases j using Fin.cases <;> simp_all
    exact h _ _ e

theorem bProd_cons {n : ℕ} (A : BPair) (i : Fin 2) (v : BWord n) :
    bProd A (Fin.cons i v) = A i * bProd A v := by
  simp [bProd_succ]

theorem bSum_drop {n m : ℕ} (a : ℕ) (A : BPair) (u : BWord m) :
    bSum (n+1) (a+1) A u = bS A * bSum n a A u := by
  unfold bSum bS
  rw [b_split, Fin.sum_univ_two, add_mul]
  simp only [b_drop, bProd_cons, Finset.mul_sum, mul_ite, mul_zero]

theorem bSum_keep {n m : ℕ} (A : BPair) (u : BWord (m+1)) :
    bSum (n+1) 0 A u = A (u 0) * bSum n 0 A (fun j => u j.succ) := by
  unfold bSum
  rw [b_split, Finset.sum_eq_single (u 0)]
  · simp only [b_keep, true_and, bProd_cons, Finset.mul_sum, mul_ite, mul_zero]
  · intro i _ hi
    simp only [b_keep, hi, false_and, ite_false, Finset.sum_const_zero]
  · simp

theorem bSum_nil (n : ℕ) (A : BPair) (u : BWord 0) : bSum n 0 A u = bS A ^ n := by
  have h (m : ℕ) (a : ℕ) : bSum m a A u = ∑ w : BWord m, bProd A w := by
    simp [bSum]
  induction n with
  | zero => simp [h, bProd]
  | succ n ih =>
    rw [show bSum (n+1) 0 A u = bSum (n+1) (0+1) A u by rw [h,h],
      bSum_drop, ih, pow_succ']

theorem bSum_front {m n b : ℕ} (A : BPair) (u : BWord m) (hn : n = m + b) :
    bSum n 0 A u = bProd A u * bS A ^ b := by
  induction m generalizing n with
  | zero => rw [hn, zero_add, bSum_nil]; simp [bProd]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => rw [bSum_keep, bProd_succ, ih _ (by omega), mul_assoc]

theorem bSum_eq {m n a b : ℕ} (A : BPair) (u : BWord m) (hn : n = a + m + b) :
    bSum n a A u = bS A ^ a * bProd A u * bS A ^ b := by
  induction a generalizing n with
  | zero => rw [pow_zero, one_mul, bSum_front A u (b := b) (by omega)]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [bSum_drop, ih (by omega), pow_succ']
      simp only [mul_assoc]

theorem b_marg {n a b : ℕ} (hn : n = a + 3 + b) (A : BPair) (l r : BVec) :
    marg n a (mpsAmp n A l r) = mpsAmp 3 A (l ᵥ* bS A ^ a) (bS A ^ b *ᵥ r) := by
  funext u
  calc
    _ = l ⬝ᵥ (bSum n a A u *ᵥ r) := by
      unfold marg blockContract bSum
      rw [sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro w _
      split <;> simp [bProd, mpsAmp]
    _ = _ := by
      rw [bSum_eq A u hn, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      rfl

theorem bp_marg (n a : ℕ) (u : BWord 3) : BPoly (fun x => marg n a x u) := by
  unfold marg blockContract
  apply bp_sum
  intro w
  split
  · exact (bp_const _).mul (bp_var _)
  · exact bp_const _

theorem b_marg_mem {n a b : ℕ} (hn : n = a + 3 + b) (x : BTens n) (hx : x ∈ XN n) :
    marg n a x ∈ XN 3 := by
  intro p hp
  have h : BPoly (fun y => eval (marg n a y) p) :=
    bp_comp (F := marg n a) (h := fun z => eval z p) (bp_marg n a) ⟨p, fun _ => rfl⟩
  refine b_extend h (bp_const 0) (bp_const 1) ?_ x hx one_ne_zero
  rintro _ ⟨A,l,r,rfl⟩ _
  change eval (marg n a (mpsAmp n A l r)) p = 0
  rw [b_marg hn]
  exact hp _ ⟨_,_,_,rfl⟩

-- Cramer data from the first three compatibility equations.
noncomputable def bT (t : BTens 3) (j : Fin 2) : BMat :=
  Matrix.of fun i k => t ![i,j,k]

noncomputable def bH (t : BTens 3) : BSq 3 :=
  !![t ![0,0,0], t ![0,0,1], -t ![0,0,0];
     t ![0,1,0], t ![0,1,1], -t ![0,0,1];
     t ![1,0,0], t ![1,0,1], -t ![0,1,0]]

noncomputable def bU (t : BTens 3) : Fin 3 → ℂ :=
  ![t ![1,0,0], t ![1,0,1], t ![1,1,0]]

noncomputable def bC (t : BTens 3) := (bH t).adjugate *ᵥ bU t
noncomputable def bL (t : BTens 3) : BVec := ![bC t 2, (bH t).det]
noncomputable def bZ (t : BTens 3) : BVec := ![bC t 0, bC t 1]
noncomputable def bW (t : BTens 3) : BMat :=
  Matrix.of fun i j => (bL t ᵥ* bT t i) j
noncomputable def bR (t : BTens 3) := bW t *ᵥ bZ t
noncomputable def bN (t : BTens 3) (j : Fin 2) := bT t j * (bW t).adjugate
noncomputable def bJ (t : BTens 3) := bS (bN t)
noncomputable def bV (t : BTens 3) := (bW t).det
noncomputable def bD (t : BTens 3) := (bJ t).det
noncomputable def bG (t : BTens 3) :=
  (bH t).det * (bS (bT t)).det * (bV t * bD t)

noncomputable def bDen (a b : ℕ) (t : BTens 3) := bV t ^ 3 * bD t ^ (a+b)
noncomputable def bNum (n a b : ℕ) (t : BTens 3) : BTens n :=
  mpsAmp n (bN t) (bL t ᵥ* (bJ t).adjugate ^ a) ((bJ t).adjugate ^ b *ᵥ bR t)

theorem bp_T (j : Fin 2) : BPM (fun t => bT t j) := fun i k => bp_var ![i,j,k]

theorem bp_H : BPM bH := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bH] <;> first | exact bp_var _ | exact (bp_var _).neg

theorem bp_C (i) : BPoly (fun t => bC t i) := by
  apply bp_H.adj.mv (v := bU)
  intro j
  fin_cases j <;> simp [bU] <;> exact bp_var _

theorem bp_L (i) : BPoly (fun t => bL t i) := by
  fin_cases i
  · exact bp_C 2
  · exact bp_H.det

theorem bp_Z (i) : BPoly (fun t => bZ t i) := by
  fin_cases i
  · exact bp_C 0
  · exact bp_C 1

theorem bp_vm (hM : BPM M) {u : (ι → ℂ) → Fin d → ℂ}
    (hu : ∀ i, BPoly (fun x => u x i)) (j) : BPoly (fun x => (u x ᵥ* M x) j) :=
  bp_sum (fun k => (hu k).mul (hM k j))

theorem bp_W : BPM bW := fun i j => bp_vm (bp_T i) (u := bL) bp_L j

theorem bp_N (j) : BPM (fun t => bN t j) := (bp_T j).mul bp_W.adj

theorem bp_J : BPM bJ := fun i j => (bp_N 0 i j).add (bp_N 1 i j)

theorem bp_G : BPoly bG := by
  have hs : BPM (fun t => bS (bT t)) := fun i j => (bp_T 0 i j).add (bp_T 1 i j)
  exact (bp_H.det.mul hs.det).mul (bp_W.det.mul bp_J.det)

theorem bp_Den (a b : ℕ) : BPoly (bDen a b) :=
  (bp_W.det.pow 3).mul (bp_J.det.pow (a+b))

theorem bp_Num (n a b : ℕ) (w : BWord n) : BPoly (fun t => bNum n a b t w) := by
  have hr := bp_W.mv (v := bZ) bp_Z
  exact bp_dot (u := fun t => bL t ᵥ* (bJ t).adjugate ^ a)
    (v := fun t => bProd (bN t) w *ᵥ ((bJ t).adjugate ^ b *ᵥ bR t))
    (bp_vm (bp_J.adj.pow a) (u := bL) bp_L)
    ((bp_prod (A := bN) bp_N w).mv (v := fun t => (bJ t).adjugate ^ b *ᵥ bR t)
      ((bp_J.adj.pow b).mv (v := bR) hr))

noncomputable def bP (A : BPair) (l : BVec) : BMat := Matrix.of fun i => l ᵥ* A i
noncomputable def bQ (A : BPair) (r : BVec) : BMat := Matrix.of fun i j => (A j *ᵥ r) i

theorem b_triple (A : BPair) (i j k : Fin 2) :
    bProd A ![i,j,k] = A i * (A j * A k) := by
  simp [bProd, List.ofFn_succ]

theorem b_slice (A : BPair) (l r : BVec) (j) :
    bT (mpsAmp 3 A l r) j = bP A l * A j * bQ A r := by
  ext i k
  change l ⬝ᵥ (bProd A ![i,j,k] *ᵥ r) = ((l ᵥ* A i) ᵥ* A j) ⬝ᵥ (A k *ᵥ r)
  rw [b_triple, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec]

theorem b_factors {A : BPair} {l r : BVec} (h : bG (mpsAmp 3 A l r) ≠ 0) :
    (bP A l).det ≠ 0 ∧ (bS A).det ≠ 0 ∧ (bQ A r).det ≠ 0 := by
  have hs : (bS (bT (mpsAmp 3 A l r))).det ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2
  unfold bS at *
  rw [b_slice, b_slice, ← add_mul, ← mul_add, det_mul, det_mul] at hs
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).1).2, (mul_ne_zero_iff.mp hs).2⟩

theorem b_compat {A : BPair} {l r e v : BVec} (he : e ᵥ* bP A l = l)
    (hv : bQ A r *ᵥ v = r) (i j : Fin 2) :
    (bT (mpsAmp 3 A l r) j *ᵥ v) i = (e ᵥ* bT (mpsAmp 3 A l r) i) j := by
  rw [b_slice, b_slice, ← mulVec_mulVec, hv, ← mulVec_mulVec, ← vecMul_vecMul,
    ← vecMul_vecMul, he]
  rfl

theorem b_system {t : BTens 3} {e v : BVec}
    (h : ∀ i j, (bT t j *ᵥ v) i = (e ᵥ* bT t i) j) :
    bH t *ᵥ ![v 0, v 1, e 0] = e 1 • bU t := by
  have h₀ := h 0 0
  have h₁ := h 0 1
  have h₂ := h 1 0
  simp only [bT, mulVec, vecMul, dotProduct, Fin.sum_univ_two, of_apply] at h₀ h₁ h₂
  funext i
  fin_cases i <;> simp [bH, bU, mulVec, dotProduct, Fin.sum_univ_succ]
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂

theorem b_cramer {t : BTens 3} {e v : BVec} (hd : (bH t).det ≠ 0)
    (he : e ≠ 0) (h : bH t *ᵥ ![v 0, v 1, e 0] = e 1 • bU t) :
    ∃ k : ℂ, k ≠ 0 ∧ bL t = k • e ∧ bZ t = k • v := by
  have hh : (bH t).det • ![v 0, v 1, e 0] = e 1 • bC t := by
    have h' := congrArg (fun z => (bH t).adjugate *ᵥ z) h
    simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, bC] using h'
  have h₀ : (bH t).det * v 0 = e 1 * bC t 0 := congrFun hh 0
  have h₁ : (bH t).det * v 1 = e 1 * bC t 1 := congrFun hh 1
  have h₂ : (bH t).det * e 0 = e 1 * bC t 2 := congrFun hh 2
  have h1 : e 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h₂
    have h0 := (mul_eq_zero.mp h₂).resolve_left hd
    apply he
    funext i
    fin_cases i
    · exact h0
    · exact hz
  refine ⟨(bH t).det / e 1, div_ne_zero hd h1, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [bL] <;> field_simp
    linear_combination -h₂
  · funext i
    fin_cases i <;> simp [bZ] <;> field_simp
    · linear_combination -h₀
    · linear_combination -h₁

theorem b_scale {A : BPair} {l r : BVec} {t : BTens 3}
    (ht : t = mpsAmp 3 A l r) (hg : bG t ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧ bL t ᵥ* bP A l = k • l ∧ bQ A r *ᵥ bZ t = k • r := by
  subst t
  obtain ⟨hp,_,hq⟩ := b_factors hg
  let e := l ᵥ* (bP A l)⁻¹
  let v := (bQ A r)⁻¹ *ᵥ r
  have he : e ᵥ* bP A l = l := by
    dsimp [e]
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
      vecMul_one]
  have hv : bQ A r *ᵥ v = r := by
    dsimp [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq), one_mulVec]
  have he0 : e ≠ 0 := by
    intro hz
    rw [hz, zero_vecMul] at he
    have h0 : bP A l = 0 := by rw [← he]; ext i j; simp [bP]
    exact hp (by rw [h0, det_zero])
  have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).1).1
  obtain ⟨k,hk,hl,hr⟩ := b_cramer hd he0 (b_system (b_compat he hv))
  refine ⟨k,hk,?_,?_⟩
  · rw [hl, smul_vecMul, he]
  · rw [hr, mulVec_smul, hv]

theorem b_W_eq {A : BPair} {l r : BVec} {t : BTens 3} {k : ℂ}
    (ht : t = mpsAmp 3 A l r) (hl : bL t ᵥ* bP A l = k • l) :
    bW t = k • (bP A l * bQ A r) := by
  ext i j
  change (bL t ᵥ* bT t i) j = _
  rw [ht, b_slice, ← vecMul_vecMul, ← vecMul_vecMul, ← ht, hl,
    smul_vecMul, smul_vecMul]
  rfl

theorem b_R_eq {P Q : BMat} {t : BTens 3} {k : ℂ} {r : BVec}
    (hw : bW t = k • (P * Q)) (hr : Q *ᵥ bZ t = k • r) :
    bR t = k ^ 2 • (P *ᵥ r) := by
  rw [bR, hw, smul_mulVec, ← mulVec_mulVec, hr, mulVec_smul, smul_smul, sq]

theorem b_N_eq {A : BPair} {l r : BVec} {t : BTens 3} {k : ℂ}
    (ht : t = mpsAmp 3 A l r) (hk : k ≠ 0) (hq : (bQ A r).det ≠ 0)
    (hw : bW t = k • (bP A l * bQ A r)) (j) :
    bN t j * bP A l = (bV t / k) • (bP A l * A j) := by
  have h : bN t j * bW t = bV t • bT t j := by
    rw [bN, mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]
    rfl
  have hj : bT t j = bP A l * A j * bQ A r := by rw [ht, b_slice]
  rw [hw, Matrix.mul_smul, ← mul_assoc, hj] at h
  have hc := congrArg (fun X : BMat => X * (bQ A r)⁻¹) h
  simp only [Matrix.smul_mul, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq),
    mul_one] at hc
  rw [div_eq_inv_mul, ← smul_smul, ← hc, inv_smul_smul₀ hk]

theorem b_J_eq {A : BPair} {t : BTens 3} {P : BMat} {m : ℂ}
    (h : ∀ i, bN t i * P = m • (P * A i)) :
    bJ t * P = m • (P * bS A) := by
  rw [bJ, bS, bS, add_mul, h, h, ← smul_add, mul_add]

theorem b_adj_eq {P S J : BMat} {m : ℂ} (hm : m ≠ 0) (h : J * P = m • (P * S)) :
    J.adjugate * P * S = (J.det / m) • P := by
  have hc := congrArg (fun X : BMat => J.adjugate * X) h
  simp only [← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul] at hc
  rw [div_eq_inv_mul, ← smul_smul, hc, inv_smul_smul₀ hm]

theorem b_adj_pow {P S D : BMat} {u : ℂ}
    (h : D * P * S = u • P) (a : ℕ) : D ^ a * P * S ^ a = u ^ a • P := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ' D, pow_succ S, mul_assoc D, ← mul_assoc _ (S ^ a),
      mul_assoc D, ih, Matrix.mul_smul, Matrix.smul_mul, h, smul_smul, pow_succ]

theorem b_word_eq {A M : BPair} {P : BMat} {m : ℂ}
    (h : ∀ i, M i * P = m • (P * A i)) {n : ℕ} (w : BWord n) :
    bProd M w * P = m ^ n • (P * bProd A w) := by
  induction n with
  | zero => simp [bProd]
  | succ n ih =>
    rw [bProd_succ, bProd_succ, mul_assoc, ih, Matrix.mul_smul, ← mul_assoc, h,
      Matrix.smul_mul, smul_smul, mul_assoc, pow_succ]

variable {a b n : ℕ}

theorem b_right_pow {P S D : BMat} {k u : ℂ} {r R : BVec}
    (hr : R = k ^ 2 • (P *ᵥ (S ^ b *ᵥ r))) (h : D * P * S = u • P) :
    D ^ b *ᵥ R = (k ^ 2 * u ^ b) • (P *ᵥ r) := by
  rw [hr, mulVec_smul, mulVec_mulVec, mulVec_mulVec, b_adj_pow h,
    smul_mulVec, smul_smul]

theorem b_left_pow {P S D : BMat} {k u : ℂ} {l L : BVec}
    (hl : L ᵥ* P = k • (l ᵥ* S ^ a)) (h : D * P * S = u • P) (hs : S.det ≠ 0) :
    (L ᵥ* D ^ a) ᵥ* P = (u ^ a * k) • l := by
  have ht : ((L ᵥ* D ^ a) ᵥ* P) ᵥ* S ^ a = ((u ^ a * k) • l) ᵥ* S ^ a := by
    rw [vecMul_vecMul, vecMul_vecMul, ← mul_assoc, b_adj_pow h, vecMul_smul, hl,
      smul_smul, smul_vecMul]
  have hp : IsUnit (S ^ a).det := by rw [det_pow]; exact (isUnit_iff_ne_zero.mpr hs).pow a
  have hc := congrArg (fun v : BVec => v ᵥ* (S ^ a)⁻¹) ht
  change (((L ᵥ* D ^ a) ᵥ* P) ᵥ* S ^ a) ᵥ* (S ^ a)⁻¹ =
    (((u ^ a * k) • l) ᵥ* S ^ a) ᵥ* (S ^ a)⁻¹ at hc
  rw [vecMul_vecMul _ (S ^ a), vecMul_vecMul _ (S ^ a), mul_nonsing_inv _ hp,
    vecMul_one, vecMul_one] at hc
  exact hc

theorem b_scalar {a b n : ℕ} (hn : n = a + 3 + b) (k m u : ℂ) :
    (k ^ 2 * u ^ b) * (m ^ n * (u ^ a * k)) = (k * m) ^ 3 * (m * u) ^ (a+b) := by
  rw [hn, pow_add, pow_add, mul_pow, mul_pow, pow_add, pow_add]
  ring

theorem b_gauge_amp {A M : BPair} {P : BMat} {l r L R : BVec} {k u m : ℂ}
    (hn : n = a + 3 + b)
    (hl : L ᵥ* P = (u ^ a * k) • l) (hr : R = (k ^ 2 * u ^ b) • (P *ᵥ r))
    (h : ∀ i, M i * P = m • (P * A i)) (w : BWord n) :
    mpsAmp n M L R w = ((k*m) ^ 3 * (m*u) ^ (a+b)) * mpsAmp n A l r w := by
  change L ⬝ᵥ (bProd M w *ᵥ R) = _ * (l ⬝ᵥ (bProd A w *ᵥ r))
  rw [hr, mulVec_smul, dotProduct_smul, mulVec_mulVec, b_word_eq h, smul_mulVec,
    dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, hl, smul_dotProduct,
    ← b_scalar hn]
  simp only [smul_eq_mul, mul_assoc]

theorem b_nonzero {t : BTens 3} (hg : bG t ≠ 0) : bV t ≠ 0 ∧ bD t ≠ 0 :=
  mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).2

theorem b_den_ne {t : BTens 3} (a b : ℕ) (hg : bG t ≠ 0) : bDen a b t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (b_nonzero hg).1) (pow_ne_zero _ (b_nonzero hg).2)

theorem b_recover (hn : n = a + 3 + b) (A : BPair) (l r : BVec)
    (t : BTens 3) (ht : t = mpsAmp 3 A (l ᵥ* bS A ^ a) (bS A ^ b *ᵥ r))
    (hg : bG t ≠ 0) (w : BWord n) :
    bNum n a b t w = bDen a b t * mpsAmp n A l r w := by
  obtain ⟨k,hk,hl,hr⟩ := b_scale ht hg
  have hg' := hg
  rw [ht] at hg'
  obtain ⟨_,hs,hq⟩ := b_factors hg'
  have hw := b_W_eq ht hl
  have hM := b_N_eq ht hk hq hw
  let m := bV t / k
  let u := bD t / m
  have hm : m ≠ 0 := div_ne_zero (b_nonzero hg).1 hk
  have hu := b_adj_eq hm (b_J_eq hM)
  have hL := b_left_pow hl hu hs
  have hR := b_right_pow (b_R_eq hw hr) hu
  have hv : k * m = bV t := by rw [show m = bV t / k from rfl, mul_div_cancel₀ _ hk]
  have hd : m * u = bD t := by rw [show u = bD t / m from rfl, mul_div_cancel₀ _ hm]
  have hh := b_gauge_amp (m := m) (u := u) hn hL hR hM w
  rw [hv, hd] at hh
  exact hh

theorem b_recover_param (hn : n = a + 3 + b) (x : BTens n) (hx : x ∈ OBparam n)
    (hg : bG (marg n a x) ≠ 0) (w : BWord n) :
    bNum n a b (marg n a x) w = bDen a b (marg n a x) * x w := by
  obtain ⟨A,l,r,rfl⟩ := hx
  exact b_recover hn A l r _ (b_marg hn A l r) hg w

theorem b_lift (hn : n = a + 3 + b) (t : BTens 3) (ht : t ∈ OBparam 3)
    (hg : bG t ≠ 0) : ∃ x ∈ OBparam n, marg n a x = t := by
  obtain ⟨A,l,r,rfl⟩ := ht
  have hs := (b_factors hg).2.1
  have hp (k : ℕ) : IsUnit (bS A ^ k).det := by
    rw [det_pow]
    exact (isUnit_iff_ne_zero.mpr hs).pow k
  refine ⟨mpsAmp n A (l ᵥ* (bS A ^ a)⁻¹) ((bS A ^ b)⁻¹ *ᵥ r), ⟨_,_,_,rfl⟩, ?_⟩
  rw [b_marg hn, vecMul_vecMul, nonsing_inv_mul _ (hp a), vecMul_one, mulVec_mulVec,
    mul_nonsing_inv _ (hp b), one_mulVec]

theorem b_marg_smul (n a : ℕ) (c : ℂ) (x : BTens n) :
    marg n a (fun w => c * x w) = fun i => c * marg n a x i := by
  funext i
  unfold marg blockContract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp

theorem b_recover_X (hn : n = a + 3 + b) (x : BTens n) (hx : x ∈ XN n)
    (hg : bG (marg n a x) ≠ 0) (w : BWord n) :
    bNum n a b (marg n a x) w = bDen a b (marg n a x) * x w := by
  have h := bp_marg n a
  refine b_extend (bp_comp (F := marg n a) (h := fun t => bNum n a b t w) h (bp_Num n a b w))
    ((bp_comp (F := marg n a) h (bp_Den a b)).mul (bp_var w))
    (bp_comp (F := marg n a) h bp_G) ?_ x hx hg
  exact fun y hy hgy => b_recover_param hn y hy hgy w

theorem b_project_X (hn : n = a + 3 + b) (t : BTens 3) (ht : t ∈ XN 3)
    (hg : bG t ≠ 0) (i : BWord 3) :
    marg n a (bNum n a b t) i = bDen a b t * t i := by
  refine b_extend (bp_comp (F := bNum n a b) (h := fun x => marg n a x i)
    (bp_Num n a b) (bp_marg n a i)) ((bp_Den a b).mul (bp_var i)) bp_G ?_ t ht hg
  intro y hy hgy
  obtain ⟨x,hx,hxy⟩ := b_lift hn y hy hgy
  subst y
  have he := funext (b_recover_param hn x hx hgy)
  rw [he, b_marg_smul]

theorem b_num_mem (n a b : ℕ) (t : BTens 3) :
    (fun w => bNum n a b t w / bDen a b t) ∈ XN n := by
  apply b_param_mem
  refine ⟨bN t, (bDen a b t)⁻¹ • (bL t ᵥ* (bJ t).adjugate ^ a),
    (bJ t).adjugate ^ b *ᵥ bR t, ?_⟩
  funext w
  rw [bNum, mpsAmp, mpsAmp, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]

-- A small point with invertible slice sum and nonzero Cramer minor.
noncomputable def bTestA : BPair := ![!![0,1;1,0], !![1,1;0,1]]
noncomputable def bTest : BTens 3 := mpsAmp 3 bTestA ![0,1] ![1,0]

theorem b_test_slice (j : Fin 2) :
    bT bTest j = (![!![1,0;0,1], !![1,1;1,0]] : BPair) j := by
  rw [bTest, b_slice]
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [bP, bQ, bTestA, Matrix.mul_apply, vecMul, mulVec, dotProduct, Fin.sum_univ_two]

theorem b_test_data :
    bH bTest = !![1,0,-1;1,1,0;0,1,-1] ∧ bU bTest = ![0,1,1] := by
  have ht (i j k : Fin 2) : bTest ![i,j,k] = (![!![1,0;0,1], !![1,1;1,0]] : BPair) j i k := by
    change bT bTest j i k = _
    rw [b_test_slice]
  simp [bH, bU, ht]

theorem b_test_L : bL bTest = ![0,-2] := by
  norm_num [bL, bC, b_test_data.1, b_test_data.2, det_fin_three, adjugate_fin_three,
    mulVec, dotProduct, Fin.sum_univ_succ]

theorem b_test_W : bW bTest = !![0,-2;-2,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bW, b_test_L, b_test_slice, vecMul, dotProduct, Fin.sum_univ_two]

theorem b_test_G : bG bTest ≠ 0 := by
  norm_num [bG, bV, bD, bJ, bS, bN, b_test_data.1, b_test_slice, b_test_W,
    det_fin_three, det_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem b_birational (hn : n = a + 3 + b) :
    BirationalVia (XN n) (XN 3) (marg n a) := by
  obtain ⟨g,hg⟩ := bp_G
  obtain ⟨q,hq⟩ := bp_Den a b
  choose p hp using bp_Num n a b
  refine ⟨b_marg_mem hn, g, p, q, ⟨bTest,b_param_mem ⟨bTestA,![0,1],![1,0],rfl⟩,?_⟩,?_,?_⟩
  · rw [hg]
    exact b_test_G
  · intro t ht hgt
    rw [hg] at hgt
    have hd := b_den_ne a b hgt
    simp only [hp,hq]
    refine ⟨hd,b_num_mem n a b t,?_⟩
    simp only [div_eq_inv_mul, b_marg_smul]
    funext i
    rw [b_project_X hn t ht hgt, inv_mul_cancel_left₀ hd]
  · intro x hx hgx
    rw [hg] at hgx
    funext w
    simp only [hp,hq]
    exact (div_eq_iff (b_den_ne a b hgx)).mpr
      ((b_recover_X hn x hx hgx w).trans (mul_comm _ _))

theorem wishpool_solution : wishpool_target_prop := by
  intro N _ a ha
  exact ⟨b_birational (b := N - (a+3)) (by omega), b_prime N, b_prime 3⟩
