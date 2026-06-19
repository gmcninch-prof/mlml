;;; mlml-mode.el --- Major mode for MLML data files -*- lexical-binding: t; -*-

;; Author: George McNinch
;; Version: 0.1.0
;; Keywords: languages
;; Package-Requires: ((emacs "28.1"))

;;; Commentary:
;; Major mode for editing MLML data files.
;; MLML is a simple record-oriented expression language for structured data entry.

;;; Code:

(defconst mlml-font-lock-keywords
  `(;; string literals (no escape sequences in MLML)
    ("\"[^\"]*\"" . font-lock-string-face)
    ;; comments: single ; to end of line
    (";.*$" . font-lock-comment-face)
    ;; keywords
    (,(regexp-opt '("let" "import") 'words) . font-lock-keyword-face)
    ;; boolean literals
    (,(regexp-opt '("True" "False") 'words) . font-lock-constant-face)
    ;; record constructor: uppercase-leading ident before {
    ("\\b\\([A-Z][A-Za-z0-9_:.+-]*\\)\\s-*{" 1 font-lock-type-face)
    ;; field name or let-bound name: ident before =
    ("\\b\\([a-zA-Z_][a-zA-Z0-9_:.+-]*\\)\\s-*=" 1 font-lock-variable-name-face)
    ;; numeric literals
    ("\\b[0-9]+\\b" . font-lock-number-face))
  "Font-lock keywords for `mlml-mode'.")

;;;###autoload
(define-derived-mode mlml-mode prog-mode "MLML"
  "Major mode for editing MLML structured data files."
  (setq-local indent-line-function #'indent-relative)
  (setq-local comment-start "; ")
  (setq-local comment-end "")
  (setq-local comment-start-skip ";+\\s-*")
  (setq-local font-lock-defaults '(mlml-font-lock-keywords)))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.mlml\\'" . mlml-mode))

(provide 'mlml-mode)
;;; mlml-mode.el ends here
