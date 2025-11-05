# Master Project Course
The project course of the master in UniTN University in Trento.

## How to run
Install agda and emacs using your package manager.

Create or edit the file emacs adding the following lines:
```lisp
;; LOAD AGDA
(load-file (let ((coding-system-for-read 'utf-8))
       (shell-command-to-string "agda-mode locate")))
```

Open with emacs one of the file `_name_.agda` that you want to run.

To compile use Ctrl-c Ctrl-l (one after the other quickly. 
